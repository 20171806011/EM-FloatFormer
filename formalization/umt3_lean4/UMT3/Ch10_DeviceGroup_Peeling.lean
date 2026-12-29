/-
Copyright (c) 2026 UMT-3 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-3 Contributors
-/
module

public import UMT3.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Compactness.Compact

/-!
# Chapter 10: Device Group Equivalence, Whitened Distance, Closure, Gain Law, and Peeling

Formalization of Claims `H7`, `H8`, `I14`, `I15`, and `I16` from the UMT-3 monograph:
- `H7`: Passive IQ imbalance + arbitrary smooth nonzero postfilters generate all invertible
  two-view coordinate changes (`GL(2, C)`), with uniform word bounds `31` (`GL`) and `62 eta`
  (single stages), complete panel row-space invariant, and directed one-stage test `(66)`.
- `H8`: Complete whitened unitary-orbit metric `(67)` via compactness of `U(2)^F`, explicit
  power-conditioning error budget `D_X`, `4`-angle `U(2)` parameterization & `20 * pi / k` grid
  tolerance, and non-realizable Cauchy limit witness.
- `I14`: Exact closure characterization via signed active-slot operator `A_S(X)` `(68)`,
  nonnegative quadratic zero-set linearity `(69)`, approximation paths `(70)-(71)`, and
  complete positive-margin obstruction certificates `(72)-(73)`.
- `I15`: Exact inverse half-integer demixing-gain blowup law `Gamma_X(delta) ~ delta^(-nu)`
  `(74)-(77)` with explicit sharp path + self-fourth families achieving every integer `m` and
  half-integer `m + 1/2`.
- `I16`: Signed slice equivalence `(78)`, 6x6 Gram sum kernel equivalence, hereditary
  normalizability under deletion, and binary-search exponent formula `(79)`.
-/

@[expose] public section

namespace UMT3.Ch10

open scoped BigOperators

/-! ## Section 1: 2x2 Complex Matrices, Unitarity, and Frobenius Norm Helpers -/

section MatrixHelpers

/-- Explicit 2x2 complex matrix constructor `(a, b; c, d)`. -/
def mat2C (a b c d : ℂ) : Fin 2 → Fin 2 → ℂ
  | 0, 0 => a
  | 0, 1 => b
  | 1, 0 => c
  | 1, 1 => d

/-- 2x2 complex identity matrix. -/
def id2C : Fin 2 → Fin 2 → ℂ :=
  mat2C 1 0 0 1

/-- 2x2 diagonal complex matrix `diag(d1, d2)`. -/
def diag2C (d₁ d₂ : ℂ) : Fin 2 → Fin 2 → ℂ :=
  mat2C d₁ 0 0 d₂

/-- Complex conjugate transpose `Mᴴ` of a 2x2 matrix. -/
def adjoint2C (M : Fin 2 → Fin 2 → ℂ) : Fin 2 → Fin 2 → ℂ :=
  fun i j => starRingEnd ℂ (M j i)

/-- Transpose `Mᵀ` of a 2x2 complex matrix. -/
def transpose2C (M : Fin 2 → Fin 2 → ℂ) : Fin 2 → Fin 2 → ℂ :=
  fun i j => M j i

/-- Entrywise complex conjugate `conj(M)` of a 2x2 complex matrix. -/
def conjMat2C (M : Fin 2 → Fin 2 → ℂ) : Fin 2 → Fin 2 → ℂ :=
  fun i j => starRingEnd ℂ (M i j)

/-- Classical 2x2 adjugate matrix. -/
def adjugate2C (M : Fin 2 → Fin 2 → ℂ) : Fin 2 → Fin 2 → ℂ :=
  mat2C (M 1 1) (-M 0 1) (-M 1 0) (M 0 0)

/-- Squared Frobenius norm of a 2x2 complex matrix. -/
def frobSq2C (M : Fin 2 → Fin 2 → ℂ) : ℝ :=
  Complex.normSq (M 0 0) + Complex.normSq (M 0 1) +
    Complex.normSq (M 1 0) + Complex.normSq (M 1 1)

/-- Frobenius norm of a 2x2 complex matrix. -/
noncomputable def frobNorm2C (M : Fin 2 → Fin 2 → ℂ) : ℝ :=
  Real.sqrt (frobSq2C M)

/-- Matrix-vector product for 2-vectors over `ℂ`. -/
def mulVec2C (M : Fin 2 → Fin 2 → ℂ) (v : Fin 2 → ℂ) : Fin 2 → ℂ :=
  fun i => M i 0 * v 0 + M i 1 * v 1

/-- Hermitian inner product of two 2-vectors over `ℂ`. -/
def cDot2C (u v : Fin 2 → ℂ) : ℂ :=
  starRingEnd ℂ (u 0) * v 0 + starRingEnd ℂ (u 1) * v 1

/-- Squared Euclidean norm of a 2-vector over `ℂ`. -/
def vecSq2C (v : Fin 2 → ℂ) : ℝ :=
  Complex.normSq (v 0) + Complex.normSq (v 1)

lemma vecSq2C_nonneg (v : Fin 2 → ℂ) : 0 ≤ vecSq2C v :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

/-- Outer product `a * bᴴ` of two 2-vectors over `ℂ`. -/
def outer2C (a b : Fin 2 → ℂ) : Fin 2 → Fin 2 → ℂ :=
  fun i j => a i * starRingEnd ℂ (b j)

/-- 2x2 unitary predicate `Uᴴ U = I ∧ U Uᴴ = I`. -/
def IsUnitary2C (U : Fin 2 → Fin 2 → ℂ) : Prop :=
  cMatMul (adjoint2C U) U = id2C ∧ cMatMul U (adjoint2C U) = id2C

lemma mat2C_eq_iff (A B : Fin 2 → Fin 2 → ℂ) :
    A = B ↔ A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h00, h01, h10, h11⟩
    funext i j
    rcases i with ⟨_ | _ | r, hr⟩
    · rcases j with ⟨_ | _ | s, hs⟩
      · exact h00
      · exact h01
      · omega
    · rcases j with ⟨_ | _ | s, hs⟩
      · exact h10
      · exact h11
      · omega
    · omega

lemma vec2C_eq_iff (u v : Fin 2 → ℂ) :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    funext i
    rcases i with ⟨_ | _ | r, hr⟩
    · exact h0
    · exact h1
    · omega

lemma cMatMul_assoc (A B C : Fin 2 → Fin 2 → ℂ) :
    cMatMul (cMatMul A B) C = cMatMul A (cMatMul B C) := by
  rw [mat2C_eq_iff]
  unfold cMatMul
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_two, Fin.isValue]; ring
  · simp only [Fin.sum_univ_two, Fin.isValue]; ring
  · simp only [Fin.sum_univ_two, Fin.isValue]; ring
  · simp only [Fin.sum_univ_two, Fin.isValue]; ring

lemma cMatMul_id2C_left (A : Fin 2 → Fin 2 → ℂ) : cMatMul id2C A = A := by
  rw [mat2C_eq_iff]
  unfold cMatMul id2C mat2C
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_two, Fin.isValue]; ring
  · simp only [Fin.sum_univ_two, Fin.isValue]; ring
  · simp only [Fin.sum_univ_two, Fin.isValue]; ring
  · simp only [Fin.sum_univ_two, Fin.isValue]; ring

lemma cMatMul_id2C_right (A : Fin 2 → Fin 2 → ℂ) : cMatMul A id2C = A := by
  rw [mat2C_eq_iff]
  unfold cMatMul id2C mat2C
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_two, Fin.isValue]; ring
  · simp only [Fin.sum_univ_two, Fin.isValue]; ring
  · simp only [Fin.sum_univ_two, Fin.isValue]; ring
  · simp only [Fin.sum_univ_two, Fin.isValue]; ring

lemma det2C_id2C : det2C id2C = 1 := by
  unfold det2C id2C mat2C; ring

lemma adjoint2C_adjoint2C (A : Fin 2 → Fin 2 → ℂ) : adjoint2C (adjoint2C A) = A := by
  funext i j
  unfold adjoint2C
  exact Complex.ext (by simp) (by simp)

lemma adjoint2C_cMatMul (A B : Fin 2 → Fin 2 → ℂ) :
    adjoint2C (cMatMul A B) = cMatMul (adjoint2C B) (adjoint2C A) := by
  rw [mat2C_eq_iff]
  unfold adjoint2C cMatMul
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_two, Fin.isValue, map_add, map_mul]; ring
  · simp only [Fin.sum_univ_two, Fin.isValue, map_add, map_mul]; ring
  · simp only [Fin.sum_univ_two, Fin.isValue, map_add, map_mul]; ring
  · simp only [Fin.sum_univ_two, Fin.isValue, map_add, map_mul]; ring

lemma adjoint2C_id2C : adjoint2C id2C = id2C := by
  rw [mat2C_eq_iff]
  unfold adjoint2C id2C mat2C
  simp only [map_one, map_zero, and_self]

lemma isUnitary2C_adjoint2C {U : Fin 2 → Fin 2 → ℂ} (hU : IsUnitary2C U) :
    IsUnitary2C (adjoint2C U) := by
  refine ⟨?_, ?_⟩
  · rw [adjoint2C_adjoint2C]; exact hU.2
  · rw [adjoint2C_adjoint2C]; exact hU.1

lemma isUnitary2C_cMatMul {U V : Fin 2 → Fin 2 → ℂ}
    (hU : IsUnitary2C U) (hV : IsUnitary2C V) : IsUnitary2C (cMatMul U V) := by
  refine ⟨?_, ?_⟩
  · rw [adjoint2C_cMatMul, cMatMul_assoc, ← cMatMul_assoc (adjoint2C U) U V,
      hU.1, cMatMul_id2C_left, hV.1]
  · rw [adjoint2C_cMatMul, cMatMul_assoc, ← cMatMul_assoc V (adjoint2C V) (adjoint2C U),
      hV.2, cMatMul_id2C_left, hU.2]

lemma isUnitary2C_conjMat2C {U : Fin 2 → Fin 2 → ℂ} (hU : IsUnitary2C U) :
    IsUnitary2C (conjMat2C U) := by
  have hL : cMatMul (adjoint2C (conjMat2C U)) (conjMat2C U) = id2C := by
    have h0 := congrArg conjMat2C hU.1
    rw [mat2C_eq_iff] at h0 ⊢
    unfold conjMat2C adjoint2C cMatMul id2C mat2C at h0 ⊢
    simp only [Fin.sum_univ_two, Fin.isValue, map_add, map_mul, map_one, map_zero] at h0 ⊢
    exact h0
  have hR : cMatMul (conjMat2C U) (adjoint2C (conjMat2C U)) = id2C := by
    have h0 := congrArg conjMat2C hU.2
    rw [mat2C_eq_iff] at h0 ⊢
    unfold conjMat2C adjoint2C cMatMul id2C mat2C at h0 ⊢
    simp only [Fin.sum_univ_two, Fin.isValue, map_add, map_mul, map_one, map_zero] at h0 ⊢
    exact h0
  exact ⟨hL, hR⟩

lemma frobSq2C_nonneg (M : Fin 2 → Fin 2 → ℂ) : 0 ≤ frobSq2C M := by
  unfold frobSq2C
  linarith [Complex.normSq_nonneg (M 0 0), Complex.normSq_nonneg (M 0 1),
    Complex.normSq_nonneg (M 1 0), Complex.normSq_nonneg (M 1 1)]

lemma frobNorm2C_nonneg (M : Fin 2 → Fin 2 → ℂ) : 0 ≤ frobNorm2C M :=
  Real.sqrt_nonneg _

lemma frobSq2C_eq_trace_re (A : Fin 2 → Fin 2 → ℂ) :
    frobSq2C A = (cMatMul (adjoint2C A) A 0 0 + cMatMul (adjoint2C A) A 1 1).re := by
  have hns : ∀ z : ℂ, Complex.normSq z = (starRingEnd ℂ z * z).re := fun z => by
    have h : starRingEnd ℂ z * z = (Complex.normSq z : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [h, Complex.ofReal_re]
  unfold frobSq2C cMatMul adjoint2C
  simp only [Fin.sum_univ_two, Fin.isValue, Complex.add_re]
  rw [hns (A 0 0), hns (A 0 1), hns (A 1 0), hns (A 1 1)]
  ring

lemma frobSq2C_adjoint2C (A : Fin 2 → Fin 2 → ℂ) : frobSq2C (adjoint2C A) = frobSq2C A := by
  unfold frobSq2C adjoint2C
  simp only [Complex.normSq_conj]
  ring

lemma frobSq2C_conjMat2C (A : Fin 2 → Fin 2 → ℂ) : frobSq2C (conjMat2C A) = frobSq2C A := by
  unfold frobSq2C conjMat2C
  simp only [Complex.normSq_conj]

lemma frobSq2C_cMatMul_unitary_left (U A : Fin 2 → Fin 2 → ℂ) (hU : IsUnitary2C U) :
    frobSq2C (cMatMul U A) = frobSq2C A := by
  have hprod : cMatMul (adjoint2C (cMatMul U A)) (cMatMul U A) = cMatMul (adjoint2C A) A := by
    rw [adjoint2C_cMatMul, cMatMul_assoc, ← cMatMul_assoc (adjoint2C U) U A,
      hU.1, cMatMul_id2C_left]
  rw [frobSq2C_eq_trace_re, hprod, ← frobSq2C_eq_trace_re]

lemma frobSq2C_cMatMul_unitary_right (A U : Fin 2 → Fin 2 → ℂ) (hU : IsUnitary2C U) :
    frobSq2C (cMatMul A U) = frobSq2C A := by
  rw [← frobSq2C_adjoint2C, adjoint2C_cMatMul,
    frobSq2C_cMatMul_unitary_left _ _ (isUnitary2C_adjoint2C hU), frobSq2C_adjoint2C]

private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨k, hk⟩
  simp only [Fin.ext_iff]
  change k = 0 ∨ k = 1
  omega

private lemma fin4_eq (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  rcases k with ⟨m, hm⟩
  simp only [Fin.ext_iff]
  change m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3
  omega

private lemma fin8_eq (k : Fin 8) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
  rcases k with ⟨m, hm⟩
  simp only [Fin.ext_iff]
  change m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7
  omega

/-- Isometric 8-real-coordinate embedding of 2x2 complex matrices. -/
def mat2CToReal8 (M : Fin 2 → Fin 2 → ℂ) : Fin 8 → ℝ
  | ⟨0, _⟩ => (M 0 0).re
  | ⟨1, _⟩ => (M 0 0).im
  | ⟨2, _⟩ => (M 0 1).re
  | ⟨3, _⟩ => (M 0 1).im
  | ⟨4, _⟩ => (M 1 0).re
  | ⟨5, _⟩ => (M 1 0).im
  | ⟨6, _⟩ => (M 1 1).re
  | ⟨7, _⟩ => (M 1 1).im

lemma vecSqNorm_mat2CToReal8 (M : Fin 2 → Fin 2 → ℂ) :
    vecSqNorm (mat2CToReal8 M) = frobSq2C M := by
  unfold vecSqNorm frobSq2C mat2CToReal8
  rw [Fin.sum_univ_eight]
  simp only [Complex.normSq_apply, Fin.isValue]
  ring

lemma mat2CToReal8_add (A B : Fin 2 → Fin 2 → ℂ) :
    mat2CToReal8 (fun i j => A i j + B i j) =
      fun k => mat2CToReal8 A k + mat2CToReal8 B k := by
  funext k
  rcases fin8_eq k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mat2CToReal8, Complex.add_re, Complex.add_im]

lemma mat2CToReal8_sub (A B : Fin 2 → Fin 2 → ℂ) :
    mat2CToReal8 (fun i j => A i j - B i j) =
      fun k => mat2CToReal8 A k - mat2CToReal8 B k := by
  funext k
  rcases fin8_eq k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mat2CToReal8, Complex.sub_re, Complex.sub_im]

lemma frobNorm2C_add_le (A B : Fin 2 → Fin 2 → ℂ) :
    frobNorm2C (fun i j => A i j + B i j) ≤ frobNorm2C A + frobNorm2C B := by
  have hsq : vecSqNorm (fun k => mat2CToReal8 A k + mat2CToReal8 B k) ≤
      (vecNorm (mat2CToReal8 A) + vecNorm (mat2CToReal8 B)) ^ 2 := by
    have hdp := dotProd_le_vecNorm_mul (mat2CToReal8 A) (mat2CToReal8 B)
    have hexp : vecSqNorm (fun k => mat2CToReal8 A k + mat2CToReal8 B k) =
        vecSqNorm (mat2CToReal8 A) + vecSqNorm (mat2CToReal8 B) +
          2 * dotProd (mat2CToReal8 A) (mat2CToReal8 B) := by
      unfold vecSqNorm dotProd
      rw [← Finset.sum_add_distrib]
      have hmul : 2 * ∑ i : Fin 8, mat2CToReal8 A i * mat2CToReal8 B i =
          ∑ i : Fin 8, 2 * (mat2CToReal8 A i * mat2CToReal8 B i) := Finset.mul_sum _ _ _
      rw [hmul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    have ha : vecSqNorm (mat2CToReal8 A) = (vecNorm (mat2CToReal8 A)) ^ 2 := by
      unfold vecNorm; rw [Real.sq_sqrt (vecSqNorm_nonneg _)]
    have hb : vecSqNorm (mat2CToReal8 B) = (vecNorm (mat2CToReal8 B)) ^ 2 := by
      unfold vecNorm; rw [Real.sq_sqrt (vecSqNorm_nonneg _)]
    rw [hexp, ha, hb]
    nlinarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))] at hsqrt
  unfold frobNorm2C
  rw [← vecSqNorm_mat2CToReal8, mat2CToReal8_add]
  have hna : Real.sqrt (frobSq2C A) = vecNorm (mat2CToReal8 A) := by
    unfold vecNorm; rw [vecSqNorm_mat2CToReal8]
  have hnb : Real.sqrt (frobSq2C B) = vecNorm (mat2CToReal8 B) := by
    unfold vecNorm; rw [vecSqNorm_mat2CToReal8]
  rw [hna, hnb]
  exact hsqrt

lemma frobSq2C_cMatMul_le (A B : Fin 2 → Fin 2 → ℂ) :
    frobSq2C (cMatMul A B) ≤ frobSq2C A * frobSq2C B := by
  have hrow : ∀ i j : Fin 2, Complex.normSq (cMatMul A B i j) ≤
      (Complex.normSq (A i 0) + Complex.normSq (A i 1)) *
        (Complex.normSq (B 0 j) + Complex.normSq (B 1 j)) := by
    intro i j
    unfold cMatMul
    simp only [Fin.sum_univ_two, Fin.isValue]
    have hnorm : ‖A i 0 * B 0 j + A i 1 * B 1 j‖ ≤
        ‖A i 0‖ * ‖B 0 j‖ + ‖A i 1‖ * ‖B 1 j‖ := by
      calc
        ‖A i 0 * B 0 j + A i 1 * B 1 j‖ ≤ ‖A i 0 * B 0 j‖ + ‖A i 1 * B 1 j‖ :=
          norm_add_le _ _
        _ = ‖A i 0‖ * ‖B 0 j‖ + ‖A i 1‖ * ‖B 1 j‖ := by rw [norm_mul, norm_mul]
    have hsq : ‖A i 0 * B 0 j + A i 1 * B 1 j‖ ^ 2 ≤
        (‖A i 0‖ * ‖B 0 j‖ + ‖A i 1‖ * ‖B 1 j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hcs : (‖A i 0‖ * ‖B 0 j‖ + ‖A i 1‖ * ‖B 1 j‖) ^ 2 ≤
        (‖A i 0‖ ^ 2 + ‖A i 1‖ ^ 2) * (‖B 0 j‖ ^ 2 + ‖B 1 j‖ ^ 2) := by
      nlinarith [sq_nonneg (‖A i 0‖ * ‖B 1 j‖ - ‖A i 1‖ * ‖B 0 j‖)]
    rw [Complex.sq_norm] at hsq
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm] at hcs
    exact hsq.trans hcs
  unfold frobSq2C
  have h00 := hrow 0 0
  have h01 := hrow 0 1
  have h10 := hrow 1 0
  have h11 := hrow 1 1
  nlinarith

lemma frobNorm2C_cMatMul_le (A B : Fin 2 → Fin 2 → ℂ) :
    frobNorm2C (cMatMul A B) ≤ frobNorm2C A * frobNorm2C B := by
  unfold frobNorm2C
  rw [← Real.sqrt_mul (frobSq2C_nonneg A)]
  exact Real.sqrt_le_sqrt (frobSq2C_cMatMul_le A B)

end MatrixHelpers

/-! ## Section 2: Claim H7 — Device Group Generation, Word Bounds, Invariants & Directed Test -/

section ClaimH7

/-- Passive fixed IQ imbalance matrix `M(r) = (1, r; r, 1)` for `r ∈ ℝ`. -/
def iqImbalanceMat (r : ℝ) : Fin 2 → Fin 2 → ℂ :=
  mat2C 1 (r : ℂ) (r : ℂ) 1

/-- Inverse of the fixed IQ imbalance matrix `M(r)` when `r^2 ≠ 1`. -/
noncomputable def iqImbalanceInv (r : ℝ) : Fin 2 → Fin 2 → ℂ :=
  let d : ℂ := ((1 - r ^ 2 : ℝ) : ℂ)
  mat2C (1 / d) (-(r : ℂ) / d) (-(r : ℂ) / d) (1 / d)

/-- Elementary generator steps: invertible diagonal filters, `M(r)`, or `M(r)⁻¹`. -/
inductive GenStep (r : ℝ) : Type where
  | diag (d₁ d₂ : ℂ)
  | imb
  | imbInv

/-- Matrix evaluation of a `GenStep r`. -/
noncomputable def GenStep.toMat {r : ℝ} : GenStep r → (Fin 2 → Fin 2 → ℂ)
  | .diag d₁ d₂ => diag2C d₁ d₂
  | .imb => iqImbalanceMat r
  | .imbInv => iqImbalanceInv r

/-- Nondegeneracy predicate for a generator step. -/
def GenStep.Valid {r : ℝ} : GenStep r → Prop
  | .diag d₁ d₂ => d₁ ≠ 0 ∧ d₂ ≠ 0
  | .imb => r ^ 2 ≠ 1
  | .imbInv => r ^ 2 ≠ 1

/-- Evaluate a word of generator steps by left-to-right multiplication. -/
noncomputable def evalWord {r : ℝ} : List (GenStep r) → (Fin 2 → Fin 2 → ℂ)
  | [] => id2C
  | s :: rest => cMatMul s.toMat (evalWord rest)

/-- Validity of every step in a word. -/
def ValidWord {r : ℝ} (w : List (GenStep r)) : Prop :=
  ∀ s ∈ w, s.Valid

lemma iqImbalance_mul_inv {r : ℝ} (hr : r ^ 2 ≠ 1) :
    cMatMul (iqImbalanceMat r) (iqImbalanceInv r) = id2C := by
  have hd_ne : ((1 - r ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hr.symm)
  rw [mat2C_eq_iff]
  unfold cMatMul iqImbalanceMat iqImbalanceInv id2C mat2C
  simp only [Fin.sum_univ_two, Fin.isValue]
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hd_ne]; push_cast; ring
  · field_simp [hd_ne]; ring
  · field_simp [hd_ne]; ring
  · field_simp [hd_ne]; push_cast; ring

lemma iqImbalance_inv_mul {r : ℝ} (hr : r ^ 2 ≠ 1) :
    cMatMul (iqImbalanceInv r) (iqImbalanceMat r) = id2C := by
  have hd_ne : ((1 - r ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hr.symm)
  rw [mat2C_eq_iff]
  unfold cMatMul iqImbalanceMat iqImbalanceInv id2C mat2C
  simp only [Fin.sum_univ_two, Fin.isValue]
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hd_ne]; push_cast; ring
  · field_simp [hd_ne]; ring
  · field_simp [hd_ne]; ring
  · field_simp [hd_ne]; push_cast; ring

lemma evalWord_append {r : ℝ} (w₁ w₂ : List (GenStep r)) :
    evalWord (w₁ ++ w₂) = cMatMul (evalWord w₁) (evalWord w₂) := by
  induction w₁ with
  | nil => simp only [List.nil_append, evalWord, cMatMul_id2C_left]
  | cons s rest ih =>
      simp only [List.cons_append, evalWord, ih, cMatMul_assoc]

lemma validWord_append {r : ℝ} {w₁ w₂ : List (GenStep r)}
    (h₁ : ValidWord w₁) (h₂ : ValidWord w₂) : ValidWord (w₁ ++ w₂) := by
  intro s hs
  rcases List.mem_append.mp hs with hs1 | hs2
  · exact h₁ s hs1
  · exact h₂ s hs2

/-- Swap the two axes of a generator step (preserves diagonal class and `M`, `M⁻¹`). -/
def GenStep.swapAxes {r : ℝ} : GenStep r → GenStep r
  | .diag d₁ d₂ => .diag d₂ d₁
  | .imb => .imb
  | .imbInv => .imbInv

lemma GenStep.swapAxes_valid {r : ℝ} {s : GenStep r} (hs : s.Valid) :
    s.swapAxes.Valid := by
  cases s with
  | diag d₁ d₂ => exact ⟨hs.2, hs.1⟩
  | imb => exact hs
  | imbInv => exact hs

lemma GenStep.swapAxes_toMat {r : ℝ} (s : GenStep r) :
    s.swapAxes.toMat =
      cMatMul (mat2C 0 1 1 0) (cMatMul s.toMat (mat2C 0 1 1 0)) := by
  cases s with
  | diag d₁ d₂ =>
      rw [mat2C_eq_iff]
      unfold GenStep.swapAxes GenStep.toMat diag2C cMatMul mat2C
      simp only [Fin.sum_univ_two, Fin.isValue]
      refine ⟨by ring, by ring, by ring, by ring⟩
  | imb =>
      rw [mat2C_eq_iff]
      unfold GenStep.swapAxes GenStep.toMat iqImbalanceMat cMatMul mat2C
      simp only [Fin.sum_univ_two, Fin.isValue]
      refine ⟨by ring, by ring, by ring, by ring⟩
  | imbInv =>
      rw [mat2C_eq_iff]
      unfold GenStep.swapAxes GenStep.toMat iqImbalanceInv cMatMul mat2C
      simp only [Fin.sum_univ_two, Fin.isValue]
      refine ⟨by ring, by ring, by ring, by ring⟩

lemma evalWord_swapAxes {r : ℝ} (w : List (GenStep r)) :
    evalWord (w.map GenStep.swapAxes) =
      cMatMul (mat2C 0 1 1 0) (cMatMul (evalWord w) (mat2C 0 1 1 0)) := by
  have hS2 : cMatMul (mat2C 0 1 1 0) (mat2C 0 1 1 0) = id2C := by
    rw [mat2C_eq_iff]
    unfold cMatMul id2C mat2C
    simp only [Fin.sum_univ_two, Fin.isValue]
    refine ⟨by ring, by ring, by ring, by ring⟩
  induction w with
  | nil =>
      simp only [List.map_nil, evalWord, cMatMul_id2C_left, hS2]
  | cons s rest ih =>
      simp only [List.map_cons, evalWord, GenStep.swapAxes_toMat, ih]
      calc
        cMatMul (cMatMul (mat2C 0 1 1 0) (cMatMul s.toMat (mat2C 0 1 1 0)))
            (cMatMul (mat2C 0 1 1 0) (cMatMul (evalWord rest) (mat2C 0 1 1 0)))
          = cMatMul (mat2C 0 1 1 0) (cMatMul s.toMat
              (cMatMul (cMatMul (mat2C 0 1 1 0) (mat2C 0 1 1 0))
                (cMatMul (evalWord rest) (mat2C 0 1 1 0)))) := by
              simp only [cMatMul_assoc]
        _ = cMatMul (mat2C 0 1 1 0)
              (cMatMul s.toMat (cMatMul (evalWord rest) (mat2C 0 1 1 0))) := by
              rw [hS2, cMatMul_id2C_left]
        _ = cMatMul (mat2C 0 1 1 0)
              (cMatMul (cMatMul s.toMat (evalWord rest)) (mat2C 0 1 1 0)) := by
              rw [cMatMul_assoc]

/-- Explicit 10-step word realizing arbitrary lower shear `(1, 0; c, 1)`. -/
noncomputable def lowerShearWord (r : ℝ) (c : ℂ) : List (GenStep r) :=
  let B : ℂ := ((1 + ‖c‖ : ℝ) : ℂ)
  let u : ℂ := 1 - (r : ℂ) * c / (((1 + r ^ 2 : ℝ) : ℂ) * B)
  [.diag 1 B, .imb, .diag ((r ^ 2 : ℝ) : ℂ) 1, .imbInv, .diag u 1,
    .imb, .diag (1 / ((r ^ 2 : ℝ) : ℂ)) 1, .imbInv, .diag 1 (1 / u), .diag 1 (1 / B)]

/-- Explicit 10-step word realizing arbitrary upper shear `(1, b; 0, 1)`. -/
noncomputable def upperShearWord (r : ℝ) (b : ℂ) : List (GenStep r) :=
  (lowerShearWord r b).map GenStep.swapAxes

/-- **Claim H7 (Equation 65, Exact 10-Factor Lower & Upper Shears)**:
For any fixed nonzero imbalance `0 < r < 1`:
1. `C = M diag(r^2, 1) M⁻¹ = (0, r; -r, 1 + r^2)`, and `C diag(u, 1) C⁻¹ diag(1, 1/u)` produces
   the lower shear `(1, 0; (1 + r^2)(1 - u)/r, 1)`.
2. Every lower shear `(1, 0; c, 1)` and upper shear `(1, b; 0, 1)` is realized by a valid
   word of length exactly `10` using only invertible diagonals, `M`, and `M⁻¹`. -/
theorem h7_conjugation_shear_eq65 (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    let C := cMatMul (iqImbalanceMat r)
      (cMatMul (diag2C ((r ^ 2 : ℝ) : ℂ) 1) (iqImbalanceInv r))
    let Cinv := cMatMul (iqImbalanceMat r)
      (cMatMul (diag2C (1 / ((r ^ 2 : ℝ) : ℂ)) 1) (iqImbalanceInv r))
    C = mat2C 0 (r : ℂ) (-(r : ℂ)) ((1 + r ^ 2 : ℝ) : ℂ) ∧
    (∀ u : ℂ, u ≠ 0 →
      cMatMul C (cMatMul (diag2C u 1) (cMatMul Cinv (diag2C 1 (1 / u)))) =
        mat2C 1 0 (((1 + r ^ 2 : ℝ) : ℂ) * (1 - u) / (r : ℂ)) 1) ∧
    (∀ c : ℂ, ValidWord (lowerShearWord r c) ∧ (lowerShearWord r c).length = 10 ∧
      evalWord (lowerShearWord r c) = mat2C 1 0 c 1) ∧
    (∀ b : ℂ, ValidWord (upperShearWord r b) ∧ (upperShearWord r b).length = 10 ∧
      evalWord (upperShearWord r b) = mat2C 1 b 0 1) := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hr2_lt1 : r ^ 2 < 1 := by nlinarith
  have hd_ne : ((1 - r ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith)
  have h1r2_pos : 0 < 1 + r ^ 2 := by positivity
  have h1r2_ne : ((1 + r ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr h1r2_pos.ne'
  have hr2c_ne : ((r ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hr2_pos.ne'
  intro C Cinv
  have hC : C = mat2C 0 (r : ℂ) (-(r : ℂ)) ((1 + r ^ 2 : ℝ) : ℂ) := by
    rw [mat2C_eq_iff]
    unfold C cMatMul iqImbalanceMat diag2C iqImbalanceInv mat2C
    simp only [Fin.sum_univ_two, Fin.isValue]
    refine ⟨?_, ?_, ?_, ?_⟩
    · field_simp [hd_ne]; push_cast; ring
    · field_simp [hd_ne]; push_cast; ring
    · field_simp [hd_ne]; push_cast; ring
    · field_simp [hd_ne]; push_cast; ring
  have hCinv : Cinv = cMatMul (iqImbalanceMat r)
      (cMatMul (diag2C (1 / ((r ^ 2 : ℝ) : ℂ)) 1) (iqImbalanceInv r)) := rfl
  have hCCinv : Cinv = mat2C (((1 + r ^ 2 : ℝ) : ℂ) / (r ^ 2 : ℂ)) (-(1 : ℂ) / (r : ℂ))
      ((1 : ℂ) / (r : ℂ)) 0 := by
    rw [mat2C_eq_iff]
    unfold Cinv cMatMul iqImbalanceMat diag2C iqImbalanceInv mat2C
    simp only [Fin.sum_univ_two, Fin.isValue]
    refine ⟨?_, ?_, ?_, ?_⟩
    · field_simp [hd_ne, hr2c_ne]; push_cast; ring
    · field_simp [hd_ne, hr2c_ne, hr_ne]; push_cast; ring
    · field_simp [hd_ne, hr2c_ne, hr_ne]; push_cast; ring
    · field_simp [hd_ne, hr2c_ne]; push_cast; ring
  have hshear_id : ∀ u : ℂ, u ≠ 0 →
      cMatMul C (cMatMul (diag2C u 1) (cMatMul Cinv (diag2C 1 (1 / u)))) =
        mat2C 1 0 (((1 + r ^ 2 : ℝ) : ℂ) * (1 - u) / (r : ℂ)) 1 := by
    intro u hu
    rw [hC, hCCinv, mat2C_eq_iff]
    unfold cMatMul diag2C mat2C
    simp only [Fin.sum_univ_two, Fin.isValue]
    refine ⟨?_, ?_, ?_, ?_⟩
    · field_simp [hu, hr_ne, hr2c_ne]; ring
    · field_simp [hu, hr_ne, hr2c_ne]; ring
    · field_simp [hu, hr_ne, hr2c_ne]; push_cast; ring
    · field_simp [hu, hr_ne, hr2c_ne]; ring
  have hlower : ∀ c : ℂ, ValidWord (lowerShearWord r c) ∧
      (lowerShearWord r c).length = 10 ∧ evalWord (lowerShearWord r c) = mat2C 1 0 c 1 := by
    intro c
    let B : ℝ := 1 + ‖c‖
    have hB_ge1 : 1 ≤ B := by unfold B; linarith [norm_nonneg c]
    have hB_pos : 0 < B := by linarith
    have hB_cne : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB_pos.ne'
    let u : ℂ := 1 - (r : ℂ) * c / (((1 + r ^ 2 : ℝ) : ℂ) * (B : ℂ))
    have hstep_norm : ‖(r : ℂ) * c / (((1 + r ^ 2 : ℝ) : ℂ) * (B : ℂ))‖ < 1 := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg h1r2_pos.le,
        Real.norm_of_nonneg hB_pos.le]
      have hnum : r * ‖c‖ < (1 + r ^ 2) * B := by
        have h1 : r < 1 + r ^ 2 := by nlinarith
        have h2 : ‖c‖ < B := by unfold B; linarith
        nlinarith [norm_nonneg c]
      exact (div_lt_one (mul_pos h1r2_pos hB_pos)).mpr hnum
    have hu_ne : u ≠ 0 := by
      intro hu0
      have h1 : (r : ℂ) * c / (((1 + r ^ 2 : ℝ) : ℂ) * (B : ℂ)) = 1 := by
        unfold u at hu0; exact (sub_eq_zero.mp hu0).symm
      have h2 := congrArg norm h1
      rw [norm_one] at h2
      linarith
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      unfold lowerShearWord at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨one_ne_zero, hB_cne⟩
      · exact hr2_lt1.ne
      · exact ⟨hr2c_ne, one_ne_zero⟩
      · exact hr2_lt1.ne
      · exact ⟨hu_ne, one_ne_zero⟩
      · exact hr2_lt1.ne
      · exact ⟨one_div_ne_zero hr2c_ne, one_ne_zero⟩
      · exact hr2_lt1.ne
      · exact ⟨one_ne_zero, one_div_ne_zero hu_ne⟩
      · exact ⟨one_ne_zero, one_div_ne_zero hB_cne⟩
    · unfold lowerShearWord; rfl
    · have hev : evalWord (lowerShearWord r c) =
          cMatMul (diag2C 1 (B : ℂ)) (cMatMul (cMatMul C (cMatMul (diag2C u 1)
            (cMatMul Cinv (diag2C 1 (1 / u))))) (diag2C 1 (1 / (B : ℂ)))) := by
        dsimp only [C, Cinv, B, u]
        simp only [lowerShearWord, evalWord, GenStep.toMat, cMatMul_id2C_right, cMatMul_assoc]
      rw [hev, hshear_id u hu_ne, mat2C_eq_iff]
      unfold cMatMul diag2C mat2C
      simp only [Fin.sum_univ_two, Fin.isValue]
      refine ⟨?_, ?_, ?_, ?_⟩
      · ring
      · ring
      · dsimp only [u]
        field_simp [hB_cne, h1r2_ne, hr_ne]
        ring
      · field_simp [hB_cne]; ring
  refine ⟨hC, hshear_id, hlower, ?_⟩
  intro b
  obtain ⟨hv, hlen, hev⟩ := hlower b
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    unfold upperShearWord at hs
    rcases List.mem_map.mp hs with ⟨s₀, hs₀, rfl⟩
    exact GenStep.swapAxes_valid (hv s₀ hs₀)
  · unfold upperShearWord; rw [List.length_map, hlen]
  · unfold upperShearWord
    rw [evalWord_swapAxes, hev, mat2C_eq_iff]
    unfold cMatMul mat2C
    simp only [Fin.sum_univ_two, Fin.isValue]
    refine ⟨by ring, by ring, by ring, by ring⟩

/-- **Claim H7 (Common First-Pivot Selection Across `n` Nodes)**:
For any finite collection of invertible 2x2 matrices `A : Fin n → GL(2, ℂ)`, there exists a
single common scalar `z : ℂ` (in fact a natural integer `k ≤ n`) such that the upper-left
entry of `(I + z E_{12}) A_f` is nonzero simultaneously for all `f : Fin n`. -/
theorem h7_common_pivot_exists {n : ℕ} (A : Fin n → Fin 2 → Fin 2 → ℂ)
    (hdet : ∀ f, det2C (A f) ≠ 0) :
    ∃ z : ℂ, ∀ f : Fin n, cMatMul (mat2C 1 z 0 1) (A f) 0 0 ≠ 0 := by
  let bad : Fin n → ℂ := fun f =>
    if A f 1 0 = 0 then -1 else -(A f 0 0) / (A f 1 0)
  have hnot_all : ∃ k : Fin (n + 1), ∀ f : Fin n, (k : ℂ) ≠ bad f := by
    by_contra h
    push Not at h
    choose g hg using h
    have hinj : Function.Injective g := by
      intro k₁ k₂ hgk
      have h1 : (k₁ : ℂ) = (k₂ : ℂ) := by rw [hg k₁, hgk, hg k₂]
      exact Fin.ext (Nat.cast_injective h1)
    have hcard := Fintype.card_le_of_injective g hinj
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨k, hk⟩ := hnot_all
  refine ⟨(k : ℂ), fun f => ?_⟩
  unfold cMatMul mat2C
  simp only [Fin.sum_univ_two, Fin.isValue, one_mul]
  by_cases h10 : A f 1 0 = 0
  · rw [h10, mul_zero, add_zero]
    intro h00
    apply hdet f
    unfold det2C
    rw [h00, h10]; ring
  · intro hsum
    apply hk f
    unfold bad
    have hite : (if A f 1 0 = 0 then (-1 : ℂ) else -(A f 0 0) / (A f 1 0)) =
        -(A f 0 0) / (A f 1 0) := by simp [h10]
    rw [hite]
    field_simp [h10]
    linear_combination hsum

/-- Explicit 31-step generator word for any invertible 2x2 matrix `A`. -/
noncomputable def decompose31Word (r : ℝ) (z : ℂ) (A : Fin 2 → Fin 2 → ℂ) : List (GenStep r) :=
  let B := cMatMul (mat2C 1 z 0 1) A
  let a := B 0 0
  let b := B 0 1
  let c := B 1 0
  let d := B 1 1
  upperShearWord r (-z) ++ lowerShearWord r (c / a) ++
    [.diag a (d - c * b / a)] ++ upperShearWord r (b / a)

/-- **Claim H7 (Universal 31-Factor `GL(2, ℂ)` Decomposition)**:
Every invertible 2x2 matrix `A` (`det A ≠ 0`) admits a valid `GenStep r` word of length
exactly `31` evaluating to `A`. -/
theorem h7_gl2_word_bound_31 (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (A : Fin 2 → Fin 2 → ℂ) (hdet : det2C A ≠ 0) :
    ∃ w : List (GenStep r), ValidWord w ∧ w.length = 31 ∧ evalWord w = A := by
  have h1 := h7_common_pivot_exists (fun _ : Fin 1 => A) (fun _ => hdet)
  obtain ⟨z, hz⟩ := h1
  have ha_ne : cMatMul (mat2C 1 z 0 1) A 0 0 ≠ 0 := hz 0
  let B := cMatMul (mat2C 1 z 0 1) A
  let a := B 0 0
  let b := B 0 1
  let c := B 1 0
  let d := B 1 1
  have hd_schur : d - c * b / a ≠ 0 := by
    have hdetB : det2C B = det2C A := by
      unfold B
      rw [det2C_mul]
      have hdetU : det2C (mat2C 1 z 0 1) = 1 := by unfold det2C mat2C; ring
      rw [hdetU, one_mul]
    have hdet_eq : det2C B = a * (d - c * b / a) := by
      dsimp only [a, b, c, d]
      unfold det2C
      have ha' : B 0 0 ≠ 0 := ha_ne
      field_simp [ha']
    intro h0
    rw [h0, mul_zero] at hdet_eq
    exact hdet (by rw [← hdetB, hdet_eq])
  obtain ⟨_, hl1, he1⟩ := (h7_conjugation_shear_eq65 r hr0 hr1).2.2.2 (-z)
  obtain ⟨_, hl2, he2⟩ := (h7_conjugation_shear_eq65 r hr0 hr1).2.2.1 (c / a)
  obtain ⟨_, hl3, he3⟩ := (h7_conjugation_shear_eq65 r hr0 hr1).2.2.2 (b / a)
  obtain ⟨hv1, _, _⟩ := (h7_conjugation_shear_eq65 r hr0 hr1).2.2.2 (-z)
  obtain ⟨hv2, _, _⟩ := (h7_conjugation_shear_eq65 r hr0 hr1).2.2.1 (c / a)
  obtain ⟨hv3, _, _⟩ := (h7_conjugation_shear_eq65 r hr0 hr1).2.2.2 (b / a)
  refine ⟨decompose31Word r z A, ?_, ?_, ?_⟩
  · dsimp only [decompose31Word]
    refine validWord_append (validWord_append (validWord_append hv1 hv2) ?_) hv3
    intro s hs
    simp only [List.mem_singleton] at hs
    subst hs
    exact ⟨ha_ne, hd_schur⟩
  · dsimp only [decompose31Word]
    dsimp only [a, b, c, d, B] at hl2 hl3
    simp only [List.length_append, List.length_singleton, hl1, hl2, hl3]
  · dsimp only [decompose31Word]
    change evalWord (upperShearWord r (-z) ++ lowerShearWord r (c / a) ++
      [GenStep.diag a (d - c * b / a)] ++ upperShearWord r (b / a)) = A
    rw [evalWord_append, evalWord_append, evalWord_append, he1, he2, he3]
    have hdiag : evalWord ([GenStep.diag a (d - c * b / a)] : List (GenStep r)) =
        diag2C a (d - c * b / a) := by
      simp only [evalWord, GenStep.toMat, cMatMul_id2C_right]
    have hLU : cMatMul (mat2C 1 0 (c / a) 1)
        (cMatMul (diag2C a (d - c * b / a)) (mat2C 1 (b / a) 0 1)) = B := by
      rw [mat2C_eq_iff]
      unfold cMatMul diag2C mat2C
      dsimp only [a, b, c, d]
      have ha' : B 0 0 ≠ 0 := ha_ne
      simp only [Fin.sum_univ_two, Fin.isValue]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [ha'] <;> ring
    have hAB : cMatMul (mat2C 1 (-z) 0 1) B = A := by
      dsimp only [B]
      rw [← cMatMul_assoc]
      have hinv : cMatMul (mat2C 1 (-z) 0 1) (mat2C 1 z 0 1) = id2C := by
        rw [mat2C_eq_iff]; unfold cMatMul id2C mat2C
        simp only [Fin.sum_univ_two, Fin.isValue]; refine ⟨by ring, by ring, by ring, by ring⟩
      rw [hinv, cMatMul_id2C_left]
    rw [hdiag, cMatMul_assoc, cMatMul_assoc, hLU, hAB]

/-- Single physical stage: arbitrary nonzero diagonal postfilter followed by `M(r)` or inverse
`(D M(r))⁻¹` across `n` nodes. -/
inductive StageStep (n : ℕ) (r : ℝ) : Type where
  | fwd (d₁ d₂ : Fin n → ℂ)
  | inv (d₁ d₂ : Fin n → ℂ)

/-- Validity of a single physical stage across all `n` nodes. -/
def StageStep.Valid {n : ℕ} {r : ℝ} : StageStep n r → Prop
  | .fwd d₁ d₂ => r ^ 2 ≠ 1 ∧ ∀ f, d₁ f ≠ 0 ∧ d₂ f ≠ 0
  | .inv d₁ d₂ => r ^ 2 ≠ 1 ∧ ∀ f, d₁ f ≠ 0 ∧ d₂ f ≠ 0

/-- Matrix evaluation at node `f` of a `StageStep`. -/
noncomputable def StageStep.toMat {n : ℕ} {r : ℝ} (s : StageStep n r) (f : Fin n) :
    Fin 2 → Fin 2 → ℂ :=
  match s with
  | .fwd d₁ d₂ => cMatMul (diag2C (d₁ f) (d₂ f)) (iqImbalanceMat r)
  | .inv d₁ d₂ => cMatMul (iqImbalanceInv r) (diag2C (1 / d₁ f) (1 / d₂ f))

/-- Evaluate a list of physical stages at node `f`. -/
noncomputable def evalStageList {n : ℕ} {r : ℝ} :
    List (StageStep n r) → Fin n → Fin 2 → Fin 2 → ℂ
  | [], _ => id2C
  | s :: rest, f => cMatMul (s.toMat f) (evalStageList rest f)

/-- A valid diagonal step `diag(d₁(f), d₂(f))` decomposes into two valid physical stages
`(diag(d₁, d₂) * M(r))` followed by `(M(r))⁻¹`. -/
lemma diag_as_two_stages {n : ℕ} (r : ℝ) (hr : r ^ 2 ≠ 1) (d₁ d₂ : Fin n → ℂ)
    (hd : ∀ f, d₁ f ≠ 0 ∧ d₂ f ≠ 0) :
    let s₁ : StageStep n r := .fwd d₁ d₂
    let s₂ : StageStep n r := .inv (fun _ => 1) (fun _ => 1)
    s₁.Valid ∧ s₂.Valid ∧
    ∀ f, evalStageList [s₁, s₂] f = diag2C (d₁ f) (d₂ f) := by
  intro s₁ s₂
  refine ⟨⟨hr, hd⟩, ⟨hr, fun _ => ⟨one_ne_zero, one_ne_zero⟩⟩, fun f => ?_⟩
  dsimp only [s₁, s₂]
  simp only [evalStageList, StageStep.toMat]
  rw [cMatMul_id2C_right]
  have hid1 : diag2C ((1 : ℂ) / 1) ((1 : ℂ) / 1) = id2C := by
    rw [mat2C_eq_iff]; unfold diag2C id2C mat2C; simp only [div_one, and_self]
  rw [hid1, cMatMul_id2C_right, cMatMul_assoc, iqImbalance_mul_inv hr, cMatMul_id2C_right]

/-- A uniform node-wise step where all nodes apply the same generator type simultaneously. -/
inductive UniformStep (n : ℕ) (r : ℝ) : Type where
  | diag (d₁ d₂ : Fin n → ℂ)
  | imb
  | imbInv

/-- Validity of a uniform node-wise step across all `n` nodes. -/
def UniformStep.Valid {n : ℕ} {r : ℝ} : UniformStep n r → Prop
  | .diag d₁ d₂ => ∀ f, d₁ f ≠ 0 ∧ d₂ f ≠ 0
  | .imb => r ^ 2 ≠ 1
  | .imbInv => r ^ 2 ≠ 1

/-- Convert a `UniformStep` at node `f` to a `GenStep`. -/
def UniformStep.atNode {n : ℕ} {r : ℝ} (u : UniformStep n r) (f : Fin n) : GenStep r :=
  match u with
  | .diag d₁ d₂ => .diag (d₁ f) (d₂ f)
  | .imb => .imb
  | .imbInv => .imbInv

lemma UniformStep.atNode_valid {n : ℕ} {r : ℝ} {u : UniformStep n r} (hu : u.Valid) (f : Fin n) :
    (u.atNode f).Valid := by
  cases u with
  | diag d₁ d₂ => exact hu f
  | imb => exact hu
  | imbInv => exact hu

/-- Matrix evaluation of a `UniformStep` at node `f`. -/
noncomputable def UniformStep.toMat {n : ℕ} {r : ℝ} (u : UniformStep n r) (f : Fin n) :
    Fin 2 → Fin 2 → ℂ :=
  (u.atNode f).toMat

/-- Evaluate a list of `UniformStep`s at node `f`. -/
noncomputable def evalUniformList {n : ℕ} {r : ℝ} :
    List (UniformStep n r) → Fin n → Fin 2 → Fin 2 → ℂ
  | [], _ => id2C
  | u :: rest, f => cMatMul (u.toMat f) (evalUniformList rest f)

/-- Every valid `UniformStep` expands to at most `2` valid physical `StageStep`s. -/
def UniformStep.toStages {n : ℕ} {r : ℝ} : UniformStep n r → List (StageStep n r)
  | .diag d₁ d₂ => [.fwd d₁ d₂, .inv (fun _ => 1) (fun _ => 1)]
  | .imb => [.fwd (fun _ => 1) (fun _ => 1)]
  | .imbInv => [.inv (fun _ => 1) (fun _ => 1)]

lemma UniformStep.toStages_spec {n : ℕ} (r : ℝ) (hr : r ^ 2 ≠ 1) (u : UniformStep n r)
    (hu : u.Valid) :
    u.toStages.length ≤ 2 ∧ (∀ st ∈ u.toStages, st.Valid) ∧
    ∀ f, evalStageList u.toStages f = u.toMat f := by
  cases u with
  | diag d₁ d₂ =>
      obtain ⟨h1, h2, h3⟩ := diag_as_two_stages r hr d₁ d₂ hu
      refine ⟨by simp only [UniformStep.toStages, List.length_cons, List.length_nil, le_refl],
        ?_, h3⟩
      intro st hst
      simp only [UniformStep.toStages, List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl
      · exact h1
      · exact h2
  | imb =>
      refine ⟨by simp only [UniformStep.toStages, List.length_cons, List.length_nil]; omega,
        ?_, ?_⟩
      · intro st hst
        simp only [UniformStep.toStages, List.mem_singleton] at hst
        subst hst
        exact ⟨hr, fun _ => ⟨one_ne_zero, one_ne_zero⟩⟩
      · intro f
        simp only [UniformStep.toStages, evalStageList, StageStep.toMat, UniformStep.toMat,
          UniformStep.atNode, GenStep.toMat]
        have hdiag1 : diag2C (1 : ℂ) 1 = id2C := by
          rw [mat2C_eq_iff]; unfold diag2C id2C mat2C; simp only [and_self]
        rw [hdiag1, cMatMul_id2C_left, cMatMul_id2C_right]
  | imbInv =>
      refine ⟨by simp only [UniformStep.toStages, List.length_cons, List.length_nil]; omega,
        ?_, ?_⟩
      · intro st hst
        simp only [UniformStep.toStages, List.mem_singleton] at hst
        subst hst
        exact ⟨hr, fun _ => ⟨one_ne_zero, one_ne_zero⟩⟩
      · intro f
        simp only [UniformStep.toStages, evalStageList, StageStep.toMat, UniformStep.toMat,
          UniformStep.atNode, GenStep.toMat]
        have hdiag1 : diag2C ((1 : ℂ) / 1) ((1 : ℂ) / 1) = id2C := by
          rw [mat2C_eq_iff]; unfold diag2C id2C mat2C; simp only [div_one, and_self]
        rw [hdiag1, cMatMul_id2C_right, cMatMul_id2C_right]

lemma evalStageList_append {n : ℕ} {r : ℝ} (l₁ l₂ : List (StageStep n r)) (f : Fin n) :
    evalStageList (l₁ ++ l₂) f = cMatMul (evalStageList l₁ f) (evalStageList l₂ f) := by
  induction l₁ with
  | nil => simp only [List.nil_append, evalStageList, cMatMul_id2C_left]
  | cons st rest ih =>
      simp only [List.cons_append, evalStageList, ih, cMatMul_assoc]

lemma evalUniformList_append {n : ℕ} {r : ℝ} (l₁ l₂ : List (UniformStep n r)) (f : Fin n) :
    evalUniformList (l₁ ++ l₂) f = cMatMul (evalUniformList l₁ f) (evalUniformList l₂ f) := by
  induction l₁ with
  | nil => simp only [List.nil_append, evalUniformList, cMatMul_id2C_left]
  | cons u rest ih =>
      simp only [List.cons_append, evalUniformList, ih, cMatMul_assoc]

lemma uniformList_to_stages {n : ℕ} (r : ℝ) (hr : r ^ 2 ≠ 1) :
    ∀ (l : List (UniformStep n r)), (∀ u ∈ l, u.Valid) →
      ∃ ls : List (StageStep n r), ls.length ≤ 2 * l.length ∧ (∀ st ∈ ls, st.Valid) ∧
        ∀ f, evalStageList ls f = evalUniformList l f
  | [], _ => ⟨[], by simp only [List.length_nil, mul_zero, le_refl],
      fun _ h => by simp only [List.not_mem_nil] at h, fun _ => rfl⟩
  | u :: rest, hv => by
      have hu : u.Valid := hv u (by simp only [List.mem_cons, true_or])
      have hrest : ∀ s ∈ rest, s.Valid :=
        fun s hs => hv s (by simp only [List.mem_cons, hs, or_true])
      obtain ⟨hl1, hv1, hev1⟩ := u.toStages_spec r hr hu
      obtain ⟨ls, hlen, hvs, hevs⟩ := uniformList_to_stages r hr rest hrest
      refine ⟨u.toStages ++ ls, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons]
        omega
      · intro st hst
        rcases List.mem_append.mp hst with h1 | h2
        · exact hv1 st h1
        · exact hvs st h2
      · intro f
        rw [evalStageList_append, hev1 f, hevs f]
        rfl

lemma evalStageList_metric_bound {n : ℕ} {r : ℝ} (Phi : (Fin n → Fin 2 → Fin 2 → ℂ) → ℝ)
    (eta : ℝ) (heta : 0 ≤ eta)
    (hstep : ∀ (W : Fin n → Fin 2 → Fin 2 → ℂ) (st : StageStep n r),
      st.Valid → |Phi (fun f => cMatMul (st.toMat f) (W f)) - Phi W| ≤ eta) :
    ∀ (l : List (StageStep n r)), (∀ st ∈ l, st.Valid) →
      ∀ Z, |Phi (fun f => cMatMul (evalStageList l f) (Z f)) - Phi Z| ≤ (l.length : ℝ) * eta
  | [], _, Z => by
      have hrew : (fun f => cMatMul (evalStageList ([] : List (StageStep n r)) f) (Z f)) = Z := by
        funext f; exact cMatMul_id2C_left (Z f)
      rw [hrew, sub_self, abs_zero]
      simp only [List.length_nil, CharP.cast_eq_zero, zero_mul, le_refl]
  | st :: rest, hvalid, Z => by
      have hst : st.Valid := hvalid st (by simp only [List.mem_cons, true_or])
      have hrest : ∀ s ∈ rest, s.Valid :=
        fun s hs => hvalid s (by simp only [List.mem_cons, hs, or_true])
      let Z' : Fin n → Fin 2 → Fin 2 → ℂ := fun f => cMatMul (evalStageList rest f) (Z f)
      have h1 := hstep Z' st hst
      have h2 := evalStageList_metric_bound Phi eta heta hstep rest hrest Z
      have hrew : (fun f => cMatMul (evalStageList (st :: rest) f) (Z f)) =
          (fun f => cMatMul (st.toMat f) (Z' f)) := by
        funext f; simp only [evalStageList, cMatMul_assoc, Z']
      rw [hrew]
      have htri : |Phi (fun f => cMatMul (st.toMat f) (Z' f)) - Phi Z| ≤
          |Phi (fun f => cMatMul (st.toMat f) (Z' f)) - Phi Z'| + |Phi Z' - Phi Z| :=
        abs_sub_le _ _ _
      have hlen : (((st :: rest).length : ℕ) : ℝ) * eta =
          eta + (rest.length : ℝ) * eta := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring
      rw [hlen]
      exact htri.trans (add_le_add h1 h2)

lemma evalUniformList_metric_bound {n : ℕ} {r : ℝ} (Phi : (Fin n → Fin 2 → Fin 2 → ℂ) → ℝ)
    (eta : ℝ) (heta : 0 ≤ eta)
    (hstep : ∀ (W : Fin n → Fin 2 → Fin 2 → ℂ) (g : Fin n → GenStep r),
      (∀ f, (g f).Valid) → |Phi (fun f => cMatMul (g f).toMat (W f)) - Phi W| ≤ eta) :
    ∀ (l : List (UniformStep n r)), (∀ u ∈ l, u.Valid) →
      ∀ Z, |Phi (fun f => cMatMul (evalUniformList l f) (Z f)) - Phi Z| ≤ (l.length : ℝ) * eta
  | [], _, Z => by
      have hrew :
          (fun f => cMatMul (evalUniformList ([] : List (UniformStep n r)) f) (Z f)) = Z := by
        funext f; exact cMatMul_id2C_left (Z f)
      rw [hrew, sub_self, abs_zero]
      simp only [List.length_nil, CharP.cast_eq_zero, zero_mul, le_refl]
  | u :: rest, hvalid, Z => by
      have hu : u.Valid := hvalid u (by simp only [List.mem_cons, true_or])
      have hrest : ∀ s ∈ rest, s.Valid :=
        fun s hs => hvalid s (by simp only [List.mem_cons, hs, or_true])
      let Z' : Fin n → Fin 2 → Fin 2 → ℂ := fun f => cMatMul (evalUniformList rest f) (Z f)
      have h1 := hstep Z' u.atNode (UniformStep.atNode_valid hu)
      have h2 := evalUniformList_metric_bound Phi eta heta hstep rest hrest Z
      have hrew : (fun f => cMatMul (evalUniformList (u :: rest) f) (Z f)) =
          (fun f => cMatMul ((u.atNode f).toMat) (Z' f)) := by
        funext f; simp only [evalUniformList, UniformStep.toMat, cMatMul_assoc, Z']
      rw [hrew]
      have htri : |Phi (fun f => cMatMul ((u.atNode f).toMat) (Z' f)) - Phi Z| ≤
          |Phi (fun f => cMatMul ((u.atNode f).toMat) (Z' f)) - Phi Z'| + |Phi Z' - Phi Z| :=
        abs_sub_le _ _ _
      have hlen : (((u :: rest).length : ℕ) : ℝ) * eta =
          eta + (rest.length : ℝ) * eta := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring
      rw [hlen]
      exact htri.trans (add_le_add h1 h2)

/-- Uniform 10-step lower shear across all `n` nodes simultaneously. -/
noncomputable def uniformLowerShear {n : ℕ} (r : ℝ) (c : Fin n → ℂ) : List (UniformStep n r) :=
  let B : Fin n → ℂ := fun f => ((1 + ‖c f‖ : ℝ) : ℂ)
  let u : Fin n → ℂ := fun f => 1 - (r : ℂ) * c f / (((1 + r ^ 2 : ℝ) : ℂ) * B f)
  [.diag (fun _ => 1) B, .imb, .diag (fun _ => ((r ^ 2 : ℝ) : ℂ)) (fun _ => 1), .imbInv,
    .diag u (fun _ => 1), .imb, .diag (fun _ => 1 / ((r ^ 2 : ℝ) : ℂ)) (fun _ => 1), .imbInv,
    .diag (fun _ => 1) (fun f => 1 / u f), .diag (fun _ => 1) (fun f => 1 / B f)]

/-- Swap axes of a uniform step across all nodes. -/
def UniformStep.swapAxes {n : ℕ} {r : ℝ} : UniformStep n r → UniformStep n r
  | .diag d₁ d₂ => .diag d₂ d₁
  | .imb => .imb
  | .imbInv => .imbInv

lemma UniformStep.swapAxes_valid {n : ℕ} {r : ℝ} {u : UniformStep n r} (hu : u.Valid) :
    u.swapAxes.Valid := by
  cases u with
  | diag d₁ d₂ => exact fun f => ⟨(hu f).2, (hu f).1⟩
  | imb => exact hu
  | imbInv => exact hu

lemma UniformStep.swapAxes_toMat {n : ℕ} {r : ℝ} (u : UniformStep n r) (f : Fin n) :
    u.swapAxes.toMat f =
      cMatMul (mat2C 0 1 1 0) (cMatMul (u.toMat f) (mat2C 0 1 1 0)) := by
  cases u with
  | diag d₁ d₂ => exact GenStep.swapAxes_toMat (.diag (d₁ f) (d₂ f))
  | imb => exact GenStep.swapAxes_toMat .imb
  | imbInv => exact GenStep.swapAxes_toMat .imbInv

lemma evalUniformList_swapAxes {n : ℕ} {r : ℝ} (l : List (UniformStep n r)) (f : Fin n) :
    evalUniformList (l.map UniformStep.swapAxes) f =
      cMatMul (mat2C 0 1 1 0) (cMatMul (evalUniformList l f) (mat2C 0 1 1 0)) := by
  have hS2 : cMatMul (mat2C 0 1 1 0) (mat2C 0 1 1 0) = id2C := by
    rw [mat2C_eq_iff]; unfold cMatMul id2C mat2C
    simp only [Fin.sum_univ_two, Fin.isValue]; refine ⟨by ring, by ring, by ring, by ring⟩
  induction l with
  | nil => simp only [List.map_nil, evalUniformList, cMatMul_id2C_left, hS2]
  | cons u rest ih =>
      simp only [List.map_cons, evalUniformList, UniformStep.swapAxes_toMat, ih]
      calc
        cMatMul (cMatMul (mat2C 0 1 1 0) (cMatMul (u.toMat f) (mat2C 0 1 1 0)))
            (cMatMul (mat2C 0 1 1 0) (cMatMul (evalUniformList rest f) (mat2C 0 1 1 0)))
          = cMatMul (mat2C 0 1 1 0) (cMatMul (u.toMat f)
              (cMatMul (cMatMul (mat2C 0 1 1 0) (mat2C 0 1 1 0))
                (cMatMul (evalUniformList rest f) (mat2C 0 1 1 0)))) := by
              simp only [cMatMul_assoc]
        _ = cMatMul (mat2C 0 1 1 0)
              (cMatMul (u.toMat f) (cMatMul (evalUniformList rest f) (mat2C 0 1 1 0))) := by
              rw [hS2, cMatMul_id2C_left]
        _ = cMatMul (mat2C 0 1 1 0)
              (cMatMul (cMatMul (u.toMat f) (evalUniformList rest f)) (mat2C 0 1 1 0)) := by
              rw [cMatMul_assoc]

/-- Uniform 10-step upper shear across all `n` nodes simultaneously. -/
noncomputable def uniformUpperShear {n : ℕ} (r : ℝ) (b : Fin n → ℂ) : List (UniformStep n r) :=
  (uniformLowerShear r b).map UniformStep.swapAxes

lemma uniformLowerShear_spec {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (c : Fin n → ℂ) :
    (∀ u ∈ uniformLowerShear r c, u.Valid) ∧
    (uniformLowerShear r c).length = 10 ∧
    ∀ f : Fin n, evalUniformList (uniformLowerShear r c) f = mat2C 1 0 (c f) 1 := by
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hr2_lt1 : r ^ 2 < 1 := by nlinarith
  have hr2_ne : r ^ 2 ≠ 1 := hr2_lt1.ne
  have hr2c_ne : ((r ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr2_pos.ne'
  have h1r2_pos : 0 < 1 + r ^ 2 := by positivity
  have hB_pos : ∀ f : Fin n, 0 < 1 + ‖c f‖ := fun f => by linarith [norm_nonneg (c f)]
  have hB_ne : ∀ f : Fin n, ((1 + ‖c f‖ : ℝ) : ℂ) ≠ 0 :=
    fun f => Complex.ofReal_ne_zero.mpr (hB_pos f).ne'
  have hu_ne : ∀ f : Fin n,
      1 - (r : ℂ) * c f / (((1 + r ^ 2 : ℝ) : ℂ) * ((1 + ‖c f‖ : ℝ) : ℂ)) ≠ 0 := by
    intro f hu0
    have hnorm : ‖(r : ℂ) * c f / (((1 + r ^ 2 : ℝ) : ℂ) * ((1 + ‖c f‖ : ℝ) : ℂ))‖ < 1 := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg h1r2_pos.le,
        Real.norm_of_nonneg (hB_pos f).le]
      have hnum : r * ‖c f‖ < (1 + r ^ 2) * (1 + ‖c f‖) := by
        have h1 : r < 1 + r ^ 2 := by nlinarith
        have h2 : ‖c f‖ < 1 + ‖c f‖ := by linarith
        nlinarith [norm_nonneg (c f)]
      exact (div_lt_one (mul_pos h1r2_pos (hB_pos f))).mpr hnum
    have h1 : (r : ℂ) * c f / (((1 + r ^ 2 : ℝ) : ℂ) * ((1 + ‖c f‖ : ℝ) : ℂ)) = 1 :=
      (sub_eq_zero.mp hu0).symm
    have h2 := congrArg norm h1
    rw [norm_one] at h2
    linarith
  have hlow := (h7_conjugation_shear_eq65 r hr0 hr1).2.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    unfold uniformLowerShear at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun f => ⟨one_ne_zero, hB_ne f⟩
    · exact hr2_ne
    · exact fun _ => ⟨hr2c_ne, one_ne_zero⟩
    · exact hr2_ne
    · exact fun f => ⟨hu_ne f, one_ne_zero⟩
    · exact hr2_ne
    · exact fun _ => ⟨one_div_ne_zero hr2c_ne, one_ne_zero⟩
    · exact hr2_ne
    · exact fun f => ⟨one_ne_zero, one_div_ne_zero (hu_ne f)⟩
    · exact fun f => ⟨one_ne_zero, one_div_ne_zero (hB_ne f)⟩
  · unfold uniformLowerShear; rfl
  · intro f
    have hev_f : evalUniformList (uniformLowerShear r c) f = evalWord (lowerShearWord r (c f)) := by
      unfold uniformLowerShear evalUniformList UniformStep.toMat UniformStep.atNode
        lowerShearWord evalWord
      rfl
    rw [hev_f]
    exact (hlow (c f)).2.2

lemma uniformUpperShear_spec {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (b : Fin n → ℂ) :
    (∀ u ∈ uniformUpperShear r b, u.Valid) ∧
    (uniformUpperShear r b).length = 10 ∧
    ∀ f : Fin n, evalUniformList (uniformUpperShear r b) f = mat2C 1 (b f) 0 1 := by
  obtain ⟨hv, hlen, hev⟩ := uniformLowerShear_spec r hr0 hr1 b
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    unfold uniformUpperShear at hu
    rcases List.mem_map.mp hu with ⟨u₀, hu₀, rfl⟩
    exact UniformStep.swapAxes_valid (hv u₀ hu₀)
  · unfold uniformUpperShear; rw [List.length_map, hlen]
  · intro f
    unfold uniformUpperShear
    rw [evalUniformList_swapAxes, hev f, mat2C_eq_iff]
    unfold cMatMul mat2C
    simp only [Fin.sum_univ_two, Fin.isValue]
    refine ⟨by ring, by ring, by ring, by ring⟩

/-- **Claim H7 (Universal `31 * eta` and `62 * eta` Single-Stage Metric Bound)**:
For any finite collection of invertible two-view matrices `A : Fin n → GL(2, ℂ)` and any
real-valued statistic `Phi : (Fin n → Fin 2 → Fin 2 → ℂ) → ℝ`:
1. If `Phi` varies by at most `eta` under any nodewise valid generator step `diag`/`imb`/`imbInv`
   acting on each node, then `|Phi (fun f => cMatMul (A f) (Z f)) - Phi Z| ≤ 31 * eta`,
   independent of the node count `n`.
2. If `Phi` varies by at most `eta` under any single physical stage `StageStep n r` (`D M` or
   `(D M)⁻¹`), then `|Phi (fun f => cMatMul (A f) (Z f)) - Phi Z| ≤ 62 * eta`,
   independent of the node count `n`. -/
theorem h7_single_stage_word_bound_62 {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (A : Fin n → Fin 2 → Fin 2 → ℂ) (hdet : ∀ f, det2C (A f) ≠ 0)
    (Z : Fin n → Fin 2 → Fin 2 → ℂ) (Phi : (Fin n → Fin 2 → Fin 2 → ℂ) → ℝ) (eta : ℝ)
    (heta : 0 ≤ eta) :
    ((∀ (W : Fin n → Fin 2 → Fin 2 → ℂ) (g : Fin n → GenStep r),
        (∀ f, (g f).Valid) → |Phi (fun f => cMatMul (g f).toMat (W f)) - Phi W| ≤ eta) →
      |Phi (fun f => cMatMul (A f) (Z f)) - Phi Z| ≤ 31 * eta) ∧
    ((∀ (W : Fin n → Fin 2 → Fin 2 → ℂ) (st : StageStep n r),
        st.Valid → |Phi (fun f => cMatMul (st.toMat f) (W f)) - Phi W| ≤ eta) →
      |Phi (fun f => cMatMul (A f) (Z f)) - Phi Z| ≤ 62 * eta) := by
  have hr2_ne : r ^ 2 ≠ 1 := by nlinarith
  obtain ⟨z, hz⟩ := h7_common_pivot_exists A hdet
  let B : Fin n → Fin 2 → Fin 2 → ℂ := fun f => cMatMul (mat2C 1 z 0 1) (A f)
  let a : Fin n → ℂ := fun f => B f 0 0
  let b : Fin n → ℂ := fun f => B f 0 1
  let c : Fin n → ℂ := fun f => B f 1 0
  let d : Fin n → ℂ := fun f => B f 1 1
  let schur : Fin n → ℂ := fun f => d f - c f * b f / a f
  have ha_ne : ∀ f, a f ≠ 0 := fun f => hz f
  have hschur_ne : ∀ f, schur f ≠ 0 := by
    intro f h0
    have hdetB : det2C (B f) = det2C (A f) := by
      unfold B; rw [det2C_mul]
      have hu : det2C (mat2C 1 z 0 1) = 1 := by unfold det2C mat2C; ring
      rw [hu, one_mul]
    have hdet_eq : det2C (B f) = a f * schur f := by
      dsimp only [a, b, c, d, schur]
      unfold det2C
      have hBf00 : B f 0 0 ≠ 0 := ha_ne f
      field_simp [hBf00]
    rw [h0, mul_zero] at hdet_eq
    exact hdet f (by rw [← hdetB, hdet_eq])
  let word : List (UniformStep n r) :=
    uniformUpperShear r (fun _ => -z) ++
      uniformLowerShear r (fun f => c f / a f) ++
      [.diag a schur] ++
      uniformUpperShear r (fun f => b f / a f)
  obtain ⟨hv1, hl1, hev1⟩ := uniformUpperShear_spec r hr0 hr1 (fun _ : Fin n => -z)
  obtain ⟨hv2, hl2, hev2⟩ := uniformLowerShear_spec r hr0 hr1 (fun f => c f / a f)
  obtain ⟨hv3, hl3, hev3⟩ := uniformUpperShear_spec r hr0 hr1 (fun f => b f / a f)
  have hword_valid : ∀ u ∈ word, u.Valid := by
    intro u hu
    dsimp only [word] at hu
    simp only [List.mem_append, List.mem_singleton] at hu
    rcases hu with ((h | h) | rfl) | h
    · exact hv1 u h
    · exact hv2 u h
    · exact fun f => ⟨ha_ne f, hschur_ne f⟩
    · exact hv3 u h
  have hword_len : word.length = 31 := by
    dsimp only [word]
    simp only [List.length_append, List.length_singleton, hl1, hl2, hl3]
  have hword_eval : ∀ f : Fin n, evalUniformList word f = A f := by
    intro f
    dsimp only [word]
    rw [evalUniformList_append, evalUniformList_append, evalUniformList_append,
      hev1 f, hev2 f, hev3 f]
    have hdiag : evalUniformList ([UniformStep.diag a schur] : List (UniformStep n r)) f =
        diag2C (a f) (schur f) := by
      simp only [evalUniformList, UniformStep.toMat, UniformStep.atNode, GenStep.toMat,
        cMatMul_id2C_right]
    have hLU : cMatMul (mat2C 1 0 (c f / a f) 1)
        (cMatMul (diag2C (a f) (schur f)) (mat2C 1 (b f / a f) 0 1)) = B f := by
      rw [mat2C_eq_iff]
      unfold cMatMul diag2C mat2C
      dsimp only [a, b, c, d, schur]
      have hBf00 : B f 0 0 ≠ 0 := ha_ne f
      simp only [Fin.sum_univ_two, Fin.isValue]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hBf00] <;> ring
    have hAB : cMatMul (mat2C 1 (-z) 0 1) (B f) = A f := by
      dsimp only [B]
      rw [← cMatMul_assoc]
      have hinv : cMatMul (mat2C 1 (-z) 0 1) (mat2C 1 z 0 1) = id2C := by
        rw [mat2C_eq_iff]; unfold cMatMul id2C mat2C
        simp only [Fin.sum_univ_two, Fin.isValue]; refine ⟨by ring, by ring, by ring, by ring⟩
      rw [hinv, cMatMul_id2C_left]
    rw [hdiag, cMatMul_assoc, cMatMul_assoc, hLU, hAB]
  have hact : (fun f => cMatMul (A f) (Z f)) =
      (fun f => cMatMul (evalUniformList word f) (Z f)) := by
    funext f; rw [hword_eval f]
  refine ⟨?_, ?_⟩
  · intro hstep
    rw [hact]
    have hbd := evalUniformList_metric_bound Phi eta heta hstep word hword_valid Z
    rw [hword_len] at hbd
    norm_num at hbd
    exact hbd
  · intro hstep
    obtain ⟨ls, hls_len, hls_valid, hls_eval⟩ := uniformList_to_stages r hr2_ne word hword_valid
    have hact_s : (fun f => cMatMul (A f) (Z f)) =
        (fun f => cMatMul (evalStageList ls f) (Z f)) := by
      funext f; rw [hls_eval f, hword_eval f]
    rw [hact_s]
    have hbd := evalStageList_metric_bound Phi eta heta hstep ls hls_valid Z
    have hlen_le : ls.length ≤ 62 := by omega
    have hlen_real : (ls.length : ℝ) ≤ 62 := by exact_mod_cast hlen_le
    exact hbd.trans (mul_le_mul_of_nonneg_right hlen_real heta)

/-- Left multiplication of a `2 × k` panel by a `2 × 2` matrix. -/
def matMulPanel {k : ℕ} (G : Fin 2 → Fin 2 → ℂ) (X : Fin 2 → Fin k → ℂ) :
    Fin 2 → Fin k → ℂ :=
  fun i j => G i 0 * X 0 j + G i 1 * X 1 j

/-- Membership of a row vector `v : Fin k → ℂ` in the row space of a `2 × k` panel `X`. -/
def InRowSpace {k : ℕ} (X : Fin 2 → Fin k → ℂ) (v : Fin k → ℂ) : Prop :=
  ∃ c₀ c₁ : ℂ, v = fun j => c₀ * X 0 j + c₁ * X 1 j

lemma matMulPanel_assoc {k : ℕ} (H G : Fin 2 → Fin 2 → ℂ) (X : Fin 2 → Fin k → ℂ) :
    matMulPanel H (matMulPanel G X) = matMulPanel (cMatMul H G) X := by
  funext i j
  unfold matMulPanel cMatMul
  simp only [Fin.sum_univ_two, Fin.isValue]
  ring

/-- **Claim H7 (Complete Row-Space Invariant for `2 × k` Panels)**:
Two `2 × k` panels `X` and `Y` satisfy `Y = G X` for some invertible `2 × 2` matrix `G`
(`det2C G ≠ 0`) if and only if they have the exact same row space (`InRowSpace X = InRowSpace Y`).
Proof handles all ranks `0`, `1`, and `2` constructively. -/
theorem h7_panel_row_space_complete_invariant {k : ℕ} (X Y : Fin 2 → Fin k → ℂ) :
    (∃ G : Fin 2 → Fin 2 → ℂ, det2C G ≠ 0 ∧ Y = matMulPanel G X) ↔
      (∀ v : Fin k → ℂ, InRowSpace X v ↔ InRowSpace Y v) := by
  constructor
  · rintro ⟨G, hdet, rfl⟩ v
    constructor
    · rintro ⟨c₀, c₁, rfl⟩
      let H := adjugate2C G
      let d := det2C G
      refine ⟨(c₀ * H 0 0 + c₁ * H 1 0) / d, (c₀ * H 0 1 + c₁ * H 1 1) / d, ?_⟩
      funext j
      have hdet' : G 0 0 * G 1 1 - G 0 1 * G 1 0 ≠ 0 := hdet
      have h1 : (c₀ * H 0 0 + c₁ * H 1 0) / d * (G 0 0 * X 0 j + G 0 1 * X 1 j) +
          (c₀ * H 0 1 + c₁ * H 1 1) / d * (G 1 0 * X 0 j + G 1 1 * X 1 j) =
          ((c₀ * H 0 0 + c₁ * H 1 0) * (G 0 0 * X 0 j + G 0 1 * X 1 j) +
            (c₀ * H 0 1 + c₁ * H 1 1) * (G 1 0 * X 0 j + G 1 1 * X 1 j)) / d := by ring
      dsimp only [H, d] at h1 ⊢
      unfold adjugate2C det2C mat2C at h1
      unfold matMulPanel adjugate2C det2C mat2C
      rw [h1, eq_div_iff hdet']
      dsimp only
      ring
    · rintro ⟨d₀, d₁, rfl⟩
      refine ⟨d₀ * G 0 0 + d₁ * G 1 0, d₀ * G 0 1 + d₁ * G 1 1, ?_⟩
      funext j
      unfold matMulPanel
      ring
  · intro hrs
    classical
    by_cases hdep : ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ (∀ j, a * X 0 j + b * X 1 j = 0)
    · by_cases hzero : (∀ j, X 0 j = 0) ∧ (∀ j, X 1 j = 0)
      · obtain ⟨c₀, c₁, hc⟩ := (hrs (Y 0)).mpr ⟨1, 0, by funext j; ring⟩
        obtain ⟨d₀, d₁, hd⟩ := (hrs (Y 1)).mpr ⟨0, 1, by funext j; ring⟩
        refine ⟨id2C, by rw [det2C_id2C]; exact one_ne_zero, ?_⟩
        funext i j
        have hY0j : Y 0 j = 0 := by rw [congrFun hc j, hzero.1 j, hzero.2 j]; ring
        have hY1j : Y 1 j = 0 := by rw [congrFun hd j, hzero.1 j, hzero.2 j]; ring
        unfold matMulPanel id2C mat2C
        rcases fin2_eq_zero_or_one i with rfl | rfl
        · rw [hY0j, hzero.1 j, hzero.2 j]; ring
        · rw [hY1j, hzero.1 j, hzero.2 j]; ring
      · have hex_row : ∃ (u : Fin k → ℂ) (s₀ s₁ : ℂ), (∃ j₀, u j₀ ≠ 0) ∧
            (s₀ ≠ 0 ∨ s₁ ≠ 0) ∧
            (∀ j, X 0 j = s₀ * u j) ∧ (∀ j, X 1 j = s₁ * u j) := by
          obtain ⟨a, b, hab, hlin⟩ := hdep
          by_cases hb0 : b = 0
          · have ha0 : a ≠ 0 := by
              rcases hab with ha | hb
              · exact ha
              · exact absurd hb0 hb
            have hx0_zero : ∀ j, X 0 j = 0 := fun j => by
              have := hlin j; rw [hb0, zero_mul, add_zero] at this
              exact (mul_eq_zero.mp this).resolve_left ha0
            have hx1_nz : ∃ j₀, X 1 j₀ ≠ 0 := by
              by_contra h1
              push Not at h1
              exact hzero ⟨hx0_zero, h1⟩
            exact ⟨X 1, 0, 1, hx1_nz, Or.inr one_ne_zero,
              fun j => by rw [hx0_zero j, zero_mul], fun j => by rw [one_mul]⟩
          · have hx0_nz : ∃ j₀, X 0 j₀ ≠ 0 := by
              by_contra h0
              push Not at h0
              apply hzero
              refine ⟨h0, fun j => ?_⟩
              have := hlin j; rw [h0 j, mul_zero, zero_add] at this
              exact (mul_eq_zero.mp this).resolve_left hb0
            refine ⟨X 0, 1, -a / b, hx0_nz, Or.inl one_ne_zero, fun j => by rw [one_mul], ?_⟩
            intro j
            have := hlin j
            field_simp [hb0]
            linear_combination this
        obtain ⟨u, s₀, s₁, ⟨j₀, hu_nz⟩, hs_nz, hX0, hX1⟩ := hex_row
        have hu_inX : InRowSpace X u := by
          rcases hs_nz with hs0 | hs1
          · exact ⟨1 / s₀, 0, by funext j; rw [hX0 j]; field_simp [hs0]; ring⟩
          · exact ⟨0, 1 / s₁, by funext j; rw [hX1 j]; field_simp [hs1]; ring⟩
        obtain ⟨c₀, c₁, huc⟩ := (hrs u).mp hu_inX
        obtain ⟨a₀, b₀, hY0_c⟩ := (hrs (Y 0)).mpr ⟨1, 0, by funext j; ring⟩
        obtain ⟨a₁, b₁, hY1_c⟩ := (hrs (Y 1)).mpr ⟨0, 1, by funext j; ring⟩
        let α : ℂ := a₀ * s₀ + b₀ * s₁
        let β : ℂ := a₁ * s₀ + b₁ * s₁
        have hY0 : ∀ j, Y 0 j = α * u j := fun j => by
          have h := congrFun hY0_c j
          rw [h, hX0 j, hX1 j]
          unfold α; ring
        have hY1 : ∀ j, Y 1 j = β * u j := fun j => by
          have h := congrFun hY1_c j
          rw [h, hX0 j, hX1 j]
          unfold β; ring
        have hαβ_nz : α ≠ 0 ∨ β ≠ 0 := by
          by_contra h0
          push Not at h0
          have hu0 : u j₀ = (c₀ * α + c₁ * β) * u j₀ := by
            calc
              u j₀ = c₀ * Y 0 j₀ + c₁ * Y 1 j₀ := congrFun huc j₀
              _ = c₀ * (α * u j₀) + c₁ * (β * u j₀) := by rw [hY0 j₀, hY1 j₀]
              _ = (c₀ * α + c₁ * β) * u j₀ := by ring
          rw [h0.1, h0.2, mul_zero, mul_zero, add_zero, zero_mul] at hu0
          exact hu_nz hu0
        let p : ℂ := if α = 0 then 1 else 0
        let q : ℂ := if α = 0 then 0 else 1
        have hpq_det : α * q - β * p ≠ 0 := by
          by_cases hα0 : α = 0
          · have hp : p = 1 := by simp [p, hα0]
            have hq : q = 0 := by simp [q, hα0]
            have hβ0 : β ≠ 0 := hαβ_nz.resolve_left (not_not.mpr hα0)
            rw [hα0, hp, hq]
            ring_nf
            exact neg_ne_zero.mpr hβ0
          · have hp : p = 0 := by simp [p, hα0]
            have hq : q = 1 := by simp [q, hα0]
            rw [hp, hq]
            ring_nf
            exact hα0
        by_cases hs0 : s₀ ≠ 0
        · let G := mat2C ((α - p * s₁) / s₀) p ((β - q * s₁) / s₀) q
          refine ⟨G, ?_, ?_⟩
          · unfold det2C G mat2C
            have hcalc : (α - p * s₁) / s₀ * q - p * ((β - q * s₁) / s₀) =
                (α * q - β * p) / s₀ := by
              field_simp [hs0]; ring
            rw [hcalc]
            exact div_ne_zero hpq_det hs0
          · funext i j
            dsimp only [G]
            unfold matMulPanel mat2C
            rw [hX0 j, hX1 j]
            rcases fin2_eq_zero_or_one i with rfl | rfl
            · rw [hY0 j]; field_simp [hs0]; ring
            · rw [hY1 j]; field_simp [hs0]; ring
        · have hs1 : s₁ ≠ 0 := hs_nz.resolve_left hs0
          let G := mat2C p ((α - p * s₀) / s₁) q ((β - q * s₀) / s₁)
          refine ⟨G, ?_, ?_⟩
          · unfold det2C G mat2C
            have hcalc : p * ((β - q * s₀) / s₁) - (α - p * s₀) / s₁ * q =
                -(α * q - β * p) / s₁ := by
              field_simp [hs1]; ring
            rw [hcalc]
            exact div_ne_zero (neg_ne_zero.mpr hpq_det) hs1
          · funext i j
            dsimp only [G]
            unfold matMulPanel mat2C
            rw [hX0 j, hX1 j]
            rcases fin2_eq_zero_or_one i with rfl | rfl
            · rw [hY0 j]; field_simp [hs1]; ring
            · rw [hY1 j]; field_simp [hs1]; ring
    · push Not at hdep
      have hli : ∀ a b : ℂ, (∀ j, a * X 0 j + b * X 1 j = 0) → a = 0 ∧ b = 0 := by
        intro a b hab
        by_contra hnz
        rw [not_and_or] at hnz
        obtain ⟨j, hj⟩ := hdep a b hnz
        exact hj (hab j)
      obtain ⟨g₀₀, g₀₁, hg0⟩ := (hrs (Y 0)).mpr ⟨1, 0, by funext j; ring⟩
      obtain ⟨g₁₀, g₁₁, hg1⟩ := (hrs (Y 1)).mpr ⟨0, 1, by funext j; ring⟩
      obtain ⟨h₀₀, h₀₁, hh0⟩ := (hrs (X 0)).mp ⟨1, 0, by funext j; ring⟩
      obtain ⟨h₁₀, h₁₁, hh1⟩ := (hrs (X 1)).mp ⟨0, 1, by funext j; ring⟩
      let G := mat2C g₀₀ g₀₁ g₁₀ g₁₁
      let H := mat2C h₀₀ h₀₁ h₁₀ h₁₁
      have hYG : Y = matMulPanel G X := by
        funext i j
        rcases fin2_eq_zero_or_one i with rfl | rfl
        · exact congrFun hg0 j
        · exact congrFun hg1 j
      have hXH : X = matMulPanel H Y := by
        funext i j
        rcases fin2_eq_zero_or_one i with rfl | rfl
        · exact congrFun hh0 j
        · exact congrFun hh1 j
      have hHG_id : cMatMul H G = id2C := by
        have hcomp : X = matMulPanel (cMatMul H G) X := by
          rw [← matMulPanel_assoc, ← hYG, ← hXH]
        have h0 := hli (cMatMul H G 0 0 - 1) (cMatMul H G 0 1) (fun j => by
          have := congrFun (congrFun hcomp 0) j
          unfold matMulPanel at this
          linear_combination -this)
        have h1 := hli (cMatMul H G 1 0) (cMatMul H G 1 1 - 1) (fun j => by
          have := congrFun (congrFun hcomp 1) j
          unfold matMulPanel at this
          linear_combination -this)
        rw [mat2C_eq_iff]
        unfold id2C mat2C
        exact ⟨sub_eq_zero.mp h0.1, h0.2, h1.1, sub_eq_zero.mp h1.2⟩
      refine ⟨G, ?_, hYG⟩
      intro hdet0
      have hmul := congrArg det2C hHG_id
      rw [det2C_mul, det2C_id2C, hdet0, mul_zero] at hmul
      exact zero_ne_one hmul

/-- **Claim H7 (Equation 66, Exact Single-Stage Directed Input-Output Test)**:
For a measured input-output pair `(X, Y)` at one node with unknown stage `D * M(u)`
(`D = diag(d₁, d₂)`, `d₁ ≠ 0`, `d₂ ≠ 0`, `M(u) = (1, u; conj u, 1)`, `normSq u < 1`):
1. At full row rank (`X` linearly independent and `Y = A X`), `Y = (D M(u)) X` iff
   `A 0 0 ≠ 0`, `A 1 1 ≠ 0`, `u = A 0 1 / A 0 0 = conj(A 1 0 / A 1 1)`, and `normSq u < 1`.
2. At rank one (`X = (x, y)ᵀ v`, `Y = (x', y')ᵀ v` with `v ≠ 0`), `(D M(u)) X = Y` for some
   nonzero `(d₁, d₂)` iff `(x + u y = 0 ↔ x' = 0) ∧ (conj u * x + y = 0 ↔ y' = 0)`.
3. At rank zero (`X = 0`), `(D M(u)) X = Y` iff `Y = 0`. -/
theorem h7_directed_single_stage_test {k : ℕ} :
    (∀ (A : Fin 2 → Fin 2 → ℂ) (X Y : Fin 2 → Fin k → ℂ) (u : ℂ),
      (∀ a b : ℂ, (∀ j, a * X 0 j + b * X 1 j = 0) → a = 0 ∧ b = 0) →
      Y = matMulPanel A X →
      ((∃ d₁ d₂ : ℂ, d₁ ≠ 0 ∧ d₂ ≠ 0 ∧ Complex.normSq u < 1 ∧
          Y = matMulPanel (cMatMul (diag2C d₁ d₂) (mat2C 1 u (starRingEnd ℂ u) 1)) X) ↔
        (A 0 0 ≠ 0 ∧ A 1 1 ≠ 0 ∧ u = A 0 1 / A 0 0 ∧
          u = starRingEnd ℂ (A 1 0 / A 1 1) ∧ Complex.normSq u < 1))) ∧
    (∀ (x y x' y' u : ℂ) (v : Fin k → ℂ), (∃ j₀, v j₀ ≠ 0) →
      ((∃ d₁ d₂ : ℂ, d₁ ≠ 0 ∧ d₂ ≠ 0 ∧
          (fun i j => (cMatMul (diag2C d₁ d₂) (mat2C 1 u (starRingEnd ℂ u) 1) i 0 * x +
            cMatMul (diag2C d₁ d₂) (mat2C 1 u (starRingEnd ℂ u) 1) i 1 * y) * v j) =
          (fun i j => (if i = 0 then x' else y') * v j)) ↔
        ((x + u * y = 0 ↔ x' = 0) ∧ (starRingEnd ℂ u * x + y = 0 ↔ y' = 0)))) ∧
    (∀ (Y : Fin 2 → Fin k → ℂ) (u : ℂ),
      (∃ d₁ d₂ : ℂ, d₁ ≠ 0 ∧ d₂ ≠ 0 ∧
        Y = matMulPanel (cMatMul (diag2C d₁ d₂) (mat2C 1 u (starRingEnd ℂ u) 1))
          (fun _ _ => 0)) ↔ Y = fun _ _ => 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A X Y u hli hY
    constructor
    · rintro ⟨d₁, d₂, hd₁, hd₂, hu, hYM⟩
      have heqM : A = cMatMul (diag2C d₁ d₂) (mat2C 1 u (starRingEnd ℂ u) 1) := by
        let M := cMatMul (diag2C d₁ d₂) (mat2C 1 u (starRingEnd ℂ u) 1)
        have hdiff : matMulPanel A X = matMulPanel M X := by rw [← hY, hYM]
        have h0 := hli (A 0 0 - M 0 0) (A 0 1 - M 0 1) (fun j => by
          have := congrFun (congrFun hdiff 0) j
          unfold matMulPanel at this
          linear_combination this)
        have h1 := hli (A 1 0 - M 1 0) (A 1 1 - M 1 1) (fun j => by
          have := congrFun (congrFun hdiff 1) j
          unfold matMulPanel at this
          linear_combination this)
        rw [mat2C_eq_iff]
        exact ⟨sub_eq_zero.mp h0.1, sub_eq_zero.mp h0.2,
          sub_eq_zero.mp h1.1, sub_eq_zero.mp h1.2⟩
      rw [heqM]
      unfold cMatMul diag2C mat2C
      simp only [Fin.sum_univ_two, Fin.isValue, zero_mul, add_zero, zero_add, mul_one]
      have hss : starRingEnd ℂ (starRingEnd ℂ u) = u := Complex.ext (by simp) (by simp)
      refine ⟨hd₁, hd₂, by field_simp [hd₁], ?_, hu⟩
      have hdiv : d₂ * starRingEnd ℂ u / d₂ = starRingEnd ℂ u := by field_simp [hd₂]
      rw [hdiv, hss]
    · rintro ⟨ha00, ha11, hu1, hu2, hu⟩
      refine ⟨A 0 0, A 1 1, ha00, ha11, hu, ?_⟩
      rw [hY]
      congr 1
      rw [mat2C_eq_iff]
      unfold cMatMul diag2C mat2C
      simp only [Fin.sum_univ_two, Fin.isValue, zero_mul, add_zero, zero_add, mul_one]
      refine ⟨trivial, ?_, ?_, trivial⟩
      · rw [hu1]; field_simp [ha00]
      · have hconj : starRingEnd ℂ u = A 1 0 / A 1 1 := by
          rw [hu2]; exact Complex.ext (by simp) (by simp)
        rw [hconj]; field_simp [ha11]
  · intro x y x' y' u v ⟨j₀, hv0⟩
    constructor
    · rintro ⟨d₁, d₂, hd₁, hd₂, hfun⟩
      have h0 := congrFun (congrFun hfun 0) j₀
      have h1 := congrFun (congrFun hfun 1) j₀
      have hi0 : (if (0 : Fin 2) = 0 then x' else y') = x' := by simp
      have hi1 : (if (1 : Fin 2) = 0 then x' else y') = y' := by simp
      rw [hi0] at h0
      rw [hi1] at h1
      unfold cMatMul diag2C mat2C at h0 h1
      simp only [Fin.sum_univ_two, Fin.isValue, zero_mul, add_zero, zero_add, mul_one] at h0 h1
      have h0' : d₁ * (x + u * y) = x' := mul_right_cancel₀ hv0 (by linear_combination h0)
      have h1' : d₂ * (starRingEnd ℂ u * x + y) = y' :=
        mul_right_cancel₀ hv0 (by linear_combination h1)
      refine ⟨?_, ?_⟩
      · rw [← h0', mul_eq_zero]; exact ⟨fun h => Or.inr h, fun h => h.resolve_left hd₁⟩
      · rw [← h1', mul_eq_zero]; exact ⟨fun h => Or.inr h, fun h => h.resolve_left hd₂⟩
    · rintro ⟨hx0, hy0⟩
      by_cases hx : x + u * y = 0 <;> by_cases hy : starRingEnd ℂ u * x + y = 0
      · have hx' : x' = 0 := hx0.mp hx
        have hy' : y' = 0 := hy0.mp hy
        refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_⟩
        funext i j
        unfold cMatMul diag2C mat2C
        rcases fin2_eq_zero_or_one i with rfl | rfl
        · simp only [Fin.sum_univ_two, Fin.isValue]
          split_ifs with h
          · rw [hx', zero_mul]; linear_combination v j * hx
          · exact absurd trivial h
        · simp only [Fin.sum_univ_two, Fin.isValue]
          split_ifs with h
          · exact absurd h (by decide)
          · rw [hy', zero_mul]; linear_combination v j * hy
      · have hx' : x' = 0 := hx0.mp hx
        refine ⟨1, y' / (starRingEnd ℂ u * x + y), one_ne_zero,
          div_ne_zero (fun h => hy (hy0.mpr h)) hy, ?_⟩
        funext i j
        unfold cMatMul diag2C mat2C
        rcases fin2_eq_zero_or_one i with rfl | rfl
        · simp only [Fin.sum_univ_two, Fin.isValue]
          split_ifs with h
          · rw [hx', zero_mul]; linear_combination v j * hx
          · exact absurd trivial h
        · simp only [Fin.sum_univ_two, Fin.isValue]
          split_ifs with h
          · exact absurd h (by decide)
          · field_simp [hy]; ring
      · have hy' : y' = 0 := hy0.mp hy
        refine ⟨x' / (x + u * y), 1, div_ne_zero (fun h => hx (hx0.mpr h)) hx, one_ne_zero, ?_⟩
        funext i j
        unfold cMatMul diag2C mat2C
        rcases fin2_eq_zero_or_one i with rfl | rfl
        · simp only [Fin.sum_univ_two, Fin.isValue]
          split_ifs with h
          · field_simp [hx]; ring
          · exact absurd trivial h
        · simp only [Fin.sum_univ_two, Fin.isValue]
          split_ifs with h
          · exact absurd h (by decide)
          · rw [hy', zero_mul]; linear_combination v j * hy
      · refine ⟨x' / (x + u * y), y' / (starRingEnd ℂ u * x + y),
          div_ne_zero (fun h => hx (hx0.mpr h)) hx,
          div_ne_zero (fun h => hy (hy0.mpr h)) hy, ?_⟩
        funext i j
        unfold cMatMul diag2C mat2C
        rcases fin2_eq_zero_or_one i with rfl | rfl
        · simp only [Fin.sum_univ_two, Fin.isValue]
          split_ifs with h
          · field_simp [hx]; ring
          · exact absurd trivial h
        · simp only [Fin.sum_univ_two, Fin.isValue]
          split_ifs with h
          · exact absurd h (by decide)
          · field_simp [hy]; ring
  · intro Y u
    constructor
    · rintro ⟨d₁, d₂, _, _, rfl⟩
      funext i j; unfold matMulPanel; ring
    · rintro rfl
      refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_⟩
      funext i j; unfold matMulPanel; ring

end ClaimH7

/-! ## Section 3: Claim H8 — Complete Whitened Distance, Power Budget & Grid Tolerance -/

section ClaimH8

/-- **Claim H8 (Whitened Congruence Unitary Equivalence & Converse Lift)**:
1. If positive Hermitian matrix square roots `S, S'` satisfy `S^2 = C`, `S'^2 = C'`, and
   `C' = G C Gᴴ` with invertible `G`, then `U = S'⁻¹ G S` is unitary (`IsUnitary2C U`).
2. Conversely, for any unitary `U`, `G = S' U S⁻¹` satisfies `G C Gᴴ = C'` and `S'⁻¹ G S = U`. -/
theorem h8_whitened_transform_and_lift
    (S Sinv S' S'inv C C' : Fin 2 → Fin 2 → ℂ)
    (hS_herm : adjoint2C S = S) (hS_sq : cMatMul S S = C)
    (hSinv_l : cMatMul Sinv S = id2C) (_hSinv_r : cMatMul S Sinv = id2C)
    (_hSinv_herm : adjoint2C Sinv = Sinv)
    (hS'_herm : adjoint2C S' = S') (hS'_sq : cMatMul S' S' = C')
    (hS'inv_l : cMatMul S'inv S' = id2C) (hS'inv_r : cMatMul S' S'inv = id2C)
    (hS'inv_herm : adjoint2C S'inv = S'inv) :
    (∀ G Ginv : Fin 2 → Fin 2 → ℂ,
      cMatMul Ginv G = id2C → cMatMul G Ginv = id2C →
      C' = cMatMul G (cMatMul C (adjoint2C G)) →
      IsUnitary2C (cMatMul S'inv (cMatMul G S))) ∧
    (∀ U : Fin 2 → Fin 2 → ℂ, IsUnitary2C U →
      let G := cMatMul S' (cMatMul U Sinv)
      cMatMul G (cMatMul C (adjoint2C G)) = C' ∧
      cMatMul S'inv (cMatMul G S) = U) := by
  refine ⟨?_, ?_⟩
  · intro G Ginv hGl _hGr hC'
    let U := cMatMul S'inv (cMatMul G S)
    let Uinv := cMatMul Sinv (cMatMul Ginv S')
    have hU_right : cMatMul U (adjoint2C U) = id2C := by
      calc
        cMatMul U (adjoint2C U)
            = cMatMul (cMatMul S'inv (cMatMul G S))
                (cMatMul (cMatMul (adjoint2C S) (adjoint2C G)) (adjoint2C S'inv)) := by
              unfold U
              rw [adjoint2C_cMatMul, adjoint2C_cMatMul]
        _ = cMatMul S'inv (cMatMul (cMatMul G (cMatMul C (adjoint2C G))) S'inv) := by
              rw [hS_herm, hS'inv_herm, ← hS_sq]
              simp only [cMatMul_assoc]
        _ = cMatMul S'inv (cMatMul C' S'inv) := by rw [← hC']
        _ = id2C := by
              rw [← hS'_sq, cMatMul_assoc S' S' S'inv,
                ← cMatMul_assoc S'inv S' (cMatMul S' S'inv), hS'inv_l,
                cMatMul_id2C_left, hS'inv_r]
    have hU_left_inv : cMatMul Uinv U = id2C := by
      calc
        cMatMul Uinv U
            = cMatMul Sinv (cMatMul Ginv (cMatMul (cMatMul S' S'inv) (cMatMul G S))) := by
              unfold U Uinv
              simp only [cMatMul_assoc]
        _ = cMatMul Sinv (cMatMul (cMatMul Ginv G) S) := by
              rw [hS'inv_r, cMatMul_id2C_left, cMatMul_assoc]
        _ = id2C := by
              rw [hGl, cMatMul_id2C_left, hSinv_l]
    have hU_adj : adjoint2C U = Uinv := by
      calc
        adjoint2C U = cMatMul id2C (adjoint2C U) := (cMatMul_id2C_left _).symm
        _ = cMatMul (cMatMul Uinv U) (adjoint2C U) := by rw [hU_left_inv]
        _ = cMatMul Uinv (cMatMul U (adjoint2C U)) := cMatMul_assoc _ _ _
        _ = Uinv := by rw [hU_right, cMatMul_id2C_right]
    refine ⟨?_, hU_right⟩
    rw [hU_adj]
    exact hU_left_inv
  · intro U hU G
    refine ⟨?_, ?_⟩
    · calc
        cMatMul G (cMatMul C (adjoint2C G))
            = cMatMul (cMatMul S' (cMatMul U Sinv))
                (cMatMul C (cMatMul (cMatMul (adjoint2C Sinv) (adjoint2C U)) (adjoint2C S'))) := by
              unfold G
              rw [adjoint2C_cMatMul, adjoint2C_cMatMul]
        _ = cMatMul S' (cMatMul U (cMatMul (cMatMul Sinv (cMatMul S S))
              (cMatMul (adjoint2C Sinv) (cMatMul (adjoint2C U) S')))) := by
              rw [hS_sq, hS'_herm]
              simp only [cMatMul_assoc]
        _ = cMatMul S' (cMatMul (cMatMul U (adjoint2C U)) S') := by
              have hmid : cMatMul Sinv (cMatMul S S) = S := by
                rw [← cMatMul_assoc, hSinv_l, cMatMul_id2C_left]
              have hmid2 : cMatMul S (adjoint2C Sinv) = id2C := by
                have hconj := congrArg adjoint2C hSinv_l
                rw [adjoint2C_cMatMul, adjoint2C_id2C, hS_herm] at hconj
                exact hconj
              rw [hmid, ← cMatMul_assoc S (adjoint2C Sinv) _, hmid2, cMatMul_id2C_left,
                ← cMatMul_assoc U (adjoint2C U) S']
        _ = C' := by
              rw [hU.2, cMatMul_id2C_left, hS'_sq]
    · calc
        cMatMul S'inv (cMatMul G S)
            = cMatMul (cMatMul S'inv S') (cMatMul U (cMatMul Sinv S)) := by
              unfold G
              simp only [cMatMul_assoc]
        _ = U := by rw [hS'inv_l, hSinv_l, cMatMul_id2C_left, cMatMul_id2C_right]

/-- A whitened 2nd-order block `(fPos, fNeg, M)`. -/
structure Block2 (n : ℕ) where
  fPos : Fin n
  fNeg : Fin n
  val : Fin 2 → Fin 2 → ℂ

/-- A whitened 4th-order block `(f1, f2, g1, g2, T)`. -/
structure Block4 (n : ℕ) where
  f₁ : Fin n
  f₂ : Fin n
  g₁ : Fin n
  g₂ : Fin n
  val : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ

/-- Finite stacked list of 2nd-order and 4th-order whitened blocks over `n` vertices. -/
structure WhitenedList (n m₂ m₄ : ℕ) where
  b2 : Fin m₂ → Block2 n
  b4 : Fin m₄ → Block4 n

/-- Action of a 2x2 matrix on leg `1` (positive) of a 4-tensor. -/
def actLeg1 (A : Fin 2 → Fin 2 → ℂ) (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ :=
  fun i₁ i₂ j₁ j₂ => ∑ p : Fin 2, A i₁ p * T p i₂ j₁ j₂

/-- Action of a 2x2 matrix on leg `2` (positive) of a 4-tensor. -/
def actLeg2 (A : Fin 2 → Fin 2 → ℂ) (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ :=
  fun i₁ i₂ j₁ j₂ => ∑ p : Fin 2, A i₂ p * T i₁ p j₁ j₂

/-- Action of conjugate of `A` on leg `3` (negative) of a 4-tensor. -/
def actLeg3Conj (A : Fin 2 → Fin 2 → ℂ) (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ :=
  fun i₁ i₂ j₁ j₂ => ∑ q : Fin 2, starRingEnd ℂ (A j₁ q) * T i₁ i₂ q j₂

/-- Action of conjugate of `A` on leg `4` (negative) of a 4-tensor. -/
def actLeg4Conj (A : Fin 2 → Fin 2 → ℂ) (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ :=
  fun i₁ i₂ j₁ j₂ => ∑ q : Fin 2, starRingEnd ℂ (A j₂ q) * T i₁ i₂ j₁ q

/-- Combined 4-leg action on a 4th-order tensor block. -/
def actBlock4 (U₁ U₂ V₁ V₂ : Fin 2 → Fin 2 → ℂ)
    (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ :=
  actLeg1 U₁ (actLeg2 U₂ (actLeg3Conj V₁ (actLeg4Conj V₂ T)))

/-- Squared Frobenius norm of a 4-tensor. -/
def frobSq4 (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) : ℝ :=
  ∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
    Complex.normSq (T i₁ i₂ j₁ j₂)

/-- Squared stacked Frobenius norm of a `WhitenedList`. -/
def stackSqNorm {n m₂ m₄ : ℕ} (X : WhitenedList n m₂ m₄) : ℝ :=
  (∑ k : Fin m₂, frobSq2C (X.b2 k).val) + (∑ k : Fin m₄, frobSq4 (X.b4 k).val)

/-- Stacked Frobenius norm `‖X‖_stack` of a `WhitenedList`. -/
noncomputable def stackNorm {n m₂ m₄ : ℕ} (X : WhitenedList n m₂ m₄) : ℝ :=
  Real.sqrt (stackSqNorm X)

/-- Difference of two `WhitenedList`s with matching slot layout. -/
def subList {n m₂ m₄ : ℕ} (X Y : WhitenedList n m₂ m₄) : WhitenedList n m₂ m₄ where
  b2 k := ⟨(X.b2 k).fPos, (X.b2 k).fNeg, fun i j => (X.b2 k).val i j - (Y.b2 k).val i j⟩
  b4 k := ⟨(X.b4 k).f₁, (X.b4 k).f₂, (X.b4 k).g₁, (X.b4 k).g₂,
    fun i₁ i₂ j₁ j₂ => (X.b4 k).val i₁ i₂ j₁ j₂ - (Y.b4 k).val i₁ i₂ j₁ j₂⟩

/-- Group action of `U : Fin n → U(2)` on a `WhitenedList`. -/
def unitaryAction {n m₂ m₄ : ℕ} (U : Fin n → Fin 2 → Fin 2 → ℂ)
    (X : WhitenedList n m₂ m₄) : WhitenedList n m₂ m₄ where
  b2 k :=
    let bk := X.b2 k
    ⟨bk.fPos, bk.fNeg, cMatMul (U bk.fPos) (cMatMul bk.val (adjoint2C (U bk.fNeg)))⟩
  b4 k :=
    let bk := X.b4 k
    ⟨bk.f₁, bk.f₂, bk.g₁, bk.g₂, actBlock4 (U bk.f₁) (U bk.f₂) (U bk.g₁) (U bk.g₂) bk.val⟩

lemma vecSq2C_mulVec2C_unitary (U : Fin 2 → Fin 2 → ℂ) (hU : IsUnitary2C U) (v : Fin 2 → ℂ) :
    vecSq2C (mulVec2C U v) = vecSq2C v := by
  have hns : ∀ z : ℂ, Complex.normSq z = (starRingEnd ℂ z * z).re := fun z => by
    have h : starRingEnd ℂ z * z = (Complex.normSq z : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [h, Complex.ofReal_re]
  have hdot : cDot2C (mulVec2C U v) (mulVec2C U v) = cDot2C v v := by
    have hmat := hU.1
    rw [mat2C_eq_iff] at hmat
    unfold cMatMul adjoint2C id2C mat2C at hmat
    simp only [Fin.sum_univ_two, Fin.isValue] at hmat
    unfold cDot2C mulVec2C
    simp only [map_add, map_mul]
    calc
      (starRingEnd ℂ (U 0 0) * starRingEnd ℂ (v 0) +
          starRingEnd ℂ (U 0 1) * starRingEnd ℂ (v 1)) * (U 0 0 * v 0 + U 0 1 * v 1) +
        (starRingEnd ℂ (U 1 0) * starRingEnd ℂ (v 0) +
          starRingEnd ℂ (U 1 1) * starRingEnd ℂ (v 1)) * (U 1 0 * v 0 + U 1 1 * v 1)
          = (starRingEnd ℂ (U 0 0) * U 0 0 + starRingEnd ℂ (U 1 0) * U 1 0) *
              (starRingEnd ℂ (v 0) * v 0) +
            (starRingEnd ℂ (U 0 0) * U 0 1 + starRingEnd ℂ (U 1 0) * U 1 1) *
              (starRingEnd ℂ (v 0) * v 1) +
            (starRingEnd ℂ (U 0 1) * U 0 0 + starRingEnd ℂ (U 1 1) * U 1 0) *
              (starRingEnd ℂ (v 1) * v 0) +
            (starRingEnd ℂ (U 0 1) * U 0 1 + starRingEnd ℂ (U 1 1) * U 1 1) *
              (starRingEnd ℂ (v 1) * v 1) := by ring
      _ = 1 * (starRingEnd ℂ (v 0) * v 0) + 0 * (starRingEnd ℂ (v 0) * v 1) +
            0 * (starRingEnd ℂ (v 1) * v 0) + 1 * (starRingEnd ℂ (v 1) * v 1) := by
          rw [hmat.1, hmat.2.1, hmat.2.2.1, hmat.2.2.2]
      _ = starRingEnd ℂ (v 0) * v 0 + starRingEnd ℂ (v 1) * v 1 := by ring
  unfold vecSq2C
  rw [hns (mulVec2C U v 0), hns (mulVec2C U v 1), hns (v 0), hns (v 1),
    ← Complex.add_re, ← Complex.add_re]
  change (cDot2C (mulVec2C U v) (mulVec2C U v)).re = (cDot2C v v).re
  rw [hdot]

lemma frobSq4_actLeg1 (U : Fin 2 → Fin 2 → ℂ) (hU : IsUnitary2C U)
    (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) : frobSq4 (actLeg1 U T) = frobSq4 T := by
  unfold frobSq4 actLeg1
  calc
    ∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
        Complex.normSq (∑ p : Fin 2, U i₁ p * T p i₂ j₁ j₂)
        = ∑ i₂ : Fin 2, ∑ j₁ : Fin 2, ∑ j₂ : Fin 2, ∑ i₁ : Fin 2,
            Complex.normSq (∑ p : Fin 2, U i₁ p * T p i₂ j₁ j₂) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i₂ _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j₁ _ => Finset.sum_comm)
    _ = ∑ i₂ : Fin 2, ∑ j₁ : Fin 2, ∑ j₂ : Fin 2, ∑ i₁ : Fin 2,
            Complex.normSq (T i₁ i₂ j₁ j₂) := by
          refine Finset.sum_congr rfl (fun i₂ _ => Finset.sum_congr rfl (fun j₁ _ =>
            Finset.sum_congr rfl (fun j₂ _ => ?_)))
          have hv := vecSq2C_mulVec2C_unitary U hU (fun p => T p i₂ j₁ j₂)
          unfold vecSq2C mulVec2C at hv
          simpa only [Fin.sum_univ_two, Fin.isValue] using hv
    _ = ∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
            Complex.normSq (T i₁ i₂ j₁ j₂) := by
          symm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i₂ _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j₁ _ => Finset.sum_comm)

lemma frobSq4_actLeg2 (U : Fin 2 → Fin 2 → ℂ) (hU : IsUnitary2C U)
    (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) : frobSq4 (actLeg2 U T) = frobSq4 T := by
  unfold frobSq4 actLeg2
  refine Finset.sum_congr rfl (fun i₁ _ => ?_)
  calc
    ∑ i₂ : Fin 2, ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
        Complex.normSq (∑ p : Fin 2, U i₂ p * T i₁ p j₁ j₂)
        = ∑ j₁ : Fin 2, ∑ j₂ : Fin 2, ∑ i₂ : Fin 2,
            Complex.normSq (∑ p : Fin 2, U i₂ p * T i₁ p j₁ j₂) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j₁ _ => Finset.sum_comm)
    _ = ∑ j₁ : Fin 2, ∑ j₂ : Fin 2, ∑ i₂ : Fin 2,
            Complex.normSq (T i₁ i₂ j₁ j₂) := by
          refine Finset.sum_congr rfl (fun j₁ _ => Finset.sum_congr rfl (fun j₂ _ => ?_))
          have hv := vecSq2C_mulVec2C_unitary U hU (fun p => T i₁ p j₁ j₂)
          unfold vecSq2C mulVec2C at hv
          simpa only [Fin.sum_univ_two, Fin.isValue] using hv
    _ = ∑ i₂ : Fin 2, ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
            Complex.normSq (T i₁ i₂ j₁ j₂) := by
          symm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j₁ _ => Finset.sum_comm)

lemma frobSq4_actLeg3Conj (U : Fin 2 → Fin 2 → ℂ) (hU : IsUnitary2C U)
    (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) : frobSq4 (actLeg3Conj U T) = frobSq4 T := by
  have hUc := isUnitary2C_conjMat2C hU
  unfold frobSq4 actLeg3Conj
  refine Finset.sum_congr rfl (fun i₁ _ => Finset.sum_congr rfl (fun i₂ _ => ?_))
  rw [Finset.sum_comm]
  calc
    ∑ j₂ : Fin 2, ∑ j₁ : Fin 2,
        Complex.normSq (∑ q : Fin 2, starRingEnd ℂ (U j₁ q) * T i₁ i₂ q j₂)
        = ∑ j₂ : Fin 2, ∑ j₁ : Fin 2, Complex.normSq (T i₁ i₂ j₁ j₂) := by
          refine Finset.sum_congr rfl (fun j₂ _ => ?_)
          have hv := vecSq2C_mulVec2C_unitary (conjMat2C U) hUc (fun q => T i₁ i₂ q j₂)
          unfold vecSq2C mulVec2C conjMat2C at hv
          simpa only [Fin.sum_univ_two, Fin.isValue] using hv
    _ = ∑ j₁ : Fin 2, ∑ j₂ : Fin 2, Complex.normSq (T i₁ i₂ j₁ j₂) := Finset.sum_comm

lemma frobSq4_actLeg4Conj (U : Fin 2 → Fin 2 → ℂ) (hU : IsUnitary2C U)
    (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) : frobSq4 (actLeg4Conj U T) = frobSq4 T := by
  have hUc := isUnitary2C_conjMat2C hU
  unfold frobSq4 actLeg4Conj
  refine Finset.sum_congr rfl (fun i₁ _ => Finset.sum_congr rfl (fun i₂ _ =>
    Finset.sum_congr rfl (fun j₁ _ => ?_)))
  have hv := vecSq2C_mulVec2C_unitary (conjMat2C U) hUc (fun q => T i₁ i₂ j₁ q)
  unfold vecSq2C mulVec2C conjMat2C at hv
  simpa only [Fin.sum_univ_two, Fin.isValue] using hv

lemma frobSq4_actBlock4 (U₁ U₂ V₁ V₂ : Fin 2 → Fin 2 → ℂ)
    (h1 : IsUnitary2C U₁) (h2 : IsUnitary2C U₂) (h3 : IsUnitary2C V₁) (h4 : IsUnitary2C V₂)
    (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    frobSq4 (actBlock4 U₁ U₂ V₁ V₂ T) = frobSq4 T := by
  unfold actBlock4
  rw [frobSq4_actLeg1 U₁ h1, frobSq4_actLeg2 U₂ h2,
    frobSq4_actLeg3Conj V₁ h3, frobSq4_actLeg4Conj V₂ h4]

lemma actLeg1_id (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) : actLeg1 id2C T = T := by
  funext i₁ i₂ j₁ j₂; unfold actLeg1 id2C mat2C
  rcases fin2_eq_zero_or_one i₁ with rfl | rfl <;>
    simp only [Fin.sum_univ_two, Fin.isValue] <;> ring

lemma actLeg2_id (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) : actLeg2 id2C T = T := by
  funext i₁ i₂ j₁ j₂; unfold actLeg2 id2C mat2C
  rcases fin2_eq_zero_or_one i₂ with rfl | rfl <;>
    simp only [Fin.sum_univ_two, Fin.isValue] <;> ring

lemma actLeg3Conj_id (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) : actLeg3Conj id2C T = T := by
  funext i₁ i₂ j₁ j₂; unfold actLeg3Conj id2C mat2C
  rcases fin2_eq_zero_or_one j₁ with rfl | rfl <;>
    simp only [Fin.sum_univ_two, Fin.isValue, map_one, map_zero] <;> ring

lemma actLeg4Conj_id (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) : actLeg4Conj id2C T = T := by
  funext i₁ i₂ j₁ j₂; unfold actLeg4Conj id2C mat2C
  rcases fin2_eq_zero_or_one j₂ with rfl | rfl <;>
    simp only [Fin.sum_univ_two, Fin.isValue, map_one, map_zero] <;> ring

lemma actLeg1_mul (A B : Fin 2 → Fin 2 → ℂ) (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    actLeg1 (cMatMul A B) T = actLeg1 A (actLeg1 B T) := by
  funext i₁ i₂ j₁ j₂; unfold actLeg1 cMatMul
  simp only [Fin.sum_univ_two, Fin.isValue]; ring

lemma actLeg2_mul (A B : Fin 2 → Fin 2 → ℂ) (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    actLeg2 (cMatMul A B) T = actLeg2 A (actLeg2 B T) := by
  funext i₁ i₂ j₁ j₂; unfold actLeg2 cMatMul
  simp only [Fin.sum_univ_two, Fin.isValue]; ring

lemma actLeg3Conj_mul (A B : Fin 2 → Fin 2 → ℂ) (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    actLeg3Conj (cMatMul A B) T = actLeg3Conj A (actLeg3Conj B T) := by
  funext i₁ i₂ j₁ j₂; unfold actLeg3Conj cMatMul
  simp only [Fin.sum_univ_two, Fin.isValue, map_add, map_mul]; ring

lemma actLeg4Conj_mul (A B : Fin 2 → Fin 2 → ℂ) (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    actLeg4Conj (cMatMul A B) T = actLeg4Conj A (actLeg4Conj B T) := by
  funext i₁ i₂ j₁ j₂; unfold actLeg4Conj cMatMul
  simp only [Fin.sum_univ_two, Fin.isValue, map_add, map_mul]; ring

lemma actLeg1_actLeg2 (A B : Fin 2 → Fin 2 → ℂ) (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    actLeg1 A (actLeg2 B T) = actLeg2 B (actLeg1 A T) := by
  funext i₁ i₂ j₁ j₂; unfold actLeg1 actLeg2
  simp only [Fin.sum_univ_two, Fin.isValue]; ring

lemma actLeg1_actLeg3 (A B : Fin 2 → Fin 2 → ℂ) (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    actLeg1 A (actLeg3Conj B T) = actLeg3Conj B (actLeg1 A T) := by
  funext i₁ i₂ j₁ j₂; unfold actLeg1 actLeg3Conj
  simp only [Fin.sum_univ_two, Fin.isValue]; ring

lemma actLeg1_actLeg4 (A B : Fin 2 → Fin 2 → ℂ) (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    actLeg1 A (actLeg4Conj B T) = actLeg4Conj B (actLeg1 A T) := by
  funext i₁ i₂ j₁ j₂; unfold actLeg1 actLeg4Conj
  simp only [Fin.sum_univ_two, Fin.isValue]; ring

lemma actLeg2_actLeg3 (A B : Fin 2 → Fin 2 → ℂ) (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    actLeg2 A (actLeg3Conj B T) = actLeg3Conj B (actLeg2 A T) := by
  funext i₁ i₂ j₁ j₂; unfold actLeg2 actLeg3Conj
  simp only [Fin.sum_univ_two, Fin.isValue]; ring

lemma actLeg2_actLeg4 (A B : Fin 2 → Fin 2 → ℂ) (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    actLeg2 A (actLeg4Conj B T) = actLeg4Conj B (actLeg2 A T) := by
  funext i₁ i₂ j₁ j₂; unfold actLeg2 actLeg4Conj
  simp only [Fin.sum_univ_two, Fin.isValue]; ring

lemma actLeg3_actLeg4 (A B : Fin 2 → Fin 2 → ℂ) (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    actLeg3Conj A (actLeg4Conj B T) = actLeg4Conj B (actLeg3Conj A T) := by
  funext i₁ i₂ j₁ j₂; unfold actLeg3Conj actLeg4Conj
  simp only [Fin.sum_univ_two, Fin.isValue]; ring

lemma unitaryAction_id {n m₂ m₄ : ℕ} (X : WhitenedList n m₂ m₄) :
    unitaryAction (fun _ => id2C) X = X := by
  cases X with | mk b2 b4 =>
  unfold unitaryAction
  congr 1
  · funext k; dsimp only
    rw [adjoint2C_id2C, cMatMul_id2C_right, cMatMul_id2C_left]
  · funext k; dsimp only
    unfold actBlock4
    rw [actLeg4Conj_id, actLeg3Conj_id, actLeg2_id, actLeg1_id]

lemma unitaryAction_mul {n m₂ m₄ : ℕ} (U V : Fin n → Fin 2 → Fin 2 → ℂ)
    (X : WhitenedList n m₂ m₄) :
    unitaryAction (fun f => cMatMul (U f) (V f)) X = unitaryAction U (unitaryAction V X) := by
  cases X with | mk b2 b4 =>
  unfold unitaryAction
  congr 1
  · funext k; dsimp only
    rw [adjoint2C_cMatMul, cMatMul_assoc, cMatMul_assoc, cMatMul_assoc]
  · funext k; dsimp only
    unfold actBlock4
    rw [actLeg1_mul, actLeg2_mul, actLeg3Conj_mul, actLeg4Conj_mul]
    rw [actLeg3_actLeg4 (V (b4 k).g₁) (U (b4 k).g₂)]
    rw [actLeg2_actLeg3 (V (b4 k).f₂) (U (b4 k).g₁),
      actLeg2_actLeg4 (V (b4 k).f₂) (U (b4 k).g₂)]
    rw [actLeg1_actLeg2 (V (b4 k).f₁) (U (b4 k).f₂),
      actLeg1_actLeg3 (V (b4 k).f₁) (U (b4 k).g₁),
      actLeg1_actLeg4 (V (b4 k).f₁) (U (b4 k).g₂)]

lemma unitaryAction_sub {n m₂ m₄ : ℕ} (U : Fin n → Fin 2 → Fin 2 → ℂ)
    (X Y : WhitenedList n m₂ m₄)
    (hmatch2 : ∀ k, (X.b2 k).fPos = (Y.b2 k).fPos ∧ (X.b2 k).fNeg = (Y.b2 k).fNeg)
    (hmatch4 : ∀ k, (X.b4 k).f₁ = (Y.b4 k).f₁ ∧ (X.b4 k).f₂ = (Y.b4 k).f₂ ∧
      (X.b4 k).g₁ = (Y.b4 k).g₁ ∧ (X.b4 k).g₂ = (Y.b4 k).g₂) :
    subList (unitaryAction U X) (unitaryAction U Y) = unitaryAction U (subList X Y) := by
  cases X with | mk b2x b4x =>
  cases Y with | mk b2y b4y =>
  unfold subList unitaryAction
  congr 1
  · funext k
    obtain ⟨hfp, hfn⟩ := hmatch2 k
    dsimp only at hfp hfn
    congr 1
    funext i j
    unfold cMatMul adjoint2C
    dsimp only
    rw [hfp, hfn]
    simp only [Fin.sum_univ_two, Fin.isValue]; ring
  · funext k
    obtain ⟨h1, h2, h3, h4⟩ := hmatch4 k
    dsimp only at h1 h2 h3 h4
    congr 1
    funext i₁ i₂ j₁ j₂
    unfold actBlock4 actLeg1 actLeg2 actLeg3Conj actLeg4Conj
    dsimp only
    rw [h1, h2, h3, h4]
    simp only [Fin.sum_univ_two, Fin.isValue]; ring

lemma stackSqNorm_nonneg {n m₂ m₄ : ℕ} (X : WhitenedList n m₂ m₄) : 0 ≤ stackSqNorm X := by
  unfold stackSqNorm
  refine add_nonneg (Finset.sum_nonneg (fun _ _ => frobSq2C_nonneg _))
    (Finset.sum_nonneg (fun _ _ => ?_))
  unfold frobSq4
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))))

lemma stackSqNorm_unitary {n m₂ m₄ : ℕ} (U : Fin n → Fin 2 → Fin 2 → ℂ)
    (hU : ∀ f, IsUnitary2C (U f)) (X : WhitenedList n m₂ m₄) :
    stackSqNorm (unitaryAction U X) = stackSqNorm X := by
  unfold stackSqNorm unitaryAction
  congr 1
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [frobSq2C_cMatMul_unitary_left _ _ (hU _),
      frobSq2C_cMatMul_unitary_right _ _ (isUnitary2C_adjoint2C (hU _))]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    exact frobSq4_actBlock4 _ _ _ _ (hU _) (hU _) (hU _) (hU _) _

lemma stackNorm_unitary {n m₂ m₄ : ℕ} (U : Fin n → Fin 2 → Fin 2 → ℂ)
    (hU : ∀ f, IsUnitary2C (U f)) (X : WhitenedList n m₂ m₄) :
    stackNorm (unitaryAction U X) = stackNorm X := by
  unfold stackNorm; rw [stackSqNorm_unitary U hU X]

lemma stackSqNorm_sub_symm {n m₂ m₄ : ℕ} (X Y : WhitenedList n m₂ m₄) :
    stackSqNorm (subList X Y) = stackSqNorm (subList Y X) := by
  unfold stackSqNorm subList
  congr 1
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    unfold frobSq2C
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    unfold frobSq4
    refine Finset.sum_congr rfl (fun i₁ _ => Finset.sum_congr rfl (fun i₂ _ =>
      Finset.sum_congr rfl (fun j₁ _ => Finset.sum_congr rfl (fun j₂ _ => ?_))))
    rw [← Complex.normSq_neg]; congr 1; ring

lemma minkowski_fin_complex {k : ℕ} (a b : Fin k → ℂ) :
    Real.sqrt (∑ i : Fin k, Complex.normSq (a i + b i)) ≤
      Real.sqrt (∑ i : Fin k, Complex.normSq (a i)) +
        Real.sqrt (∑ i : Fin k, Complex.normSq (b i)) := by
  let ra : Fin k → ℝ := fun i => ‖a i‖
  let rb : Fin k → ℝ := fun i => ‖b i‖
  have hra_sq : vecSqNorm ra = ∑ i : Fin k, Complex.normSq (a i) := by
    unfold vecSqNorm ra; refine Finset.sum_congr rfl (fun i _ => Complex.sq_norm _)
  have hrb_sq : vecSqNorm rb = ∑ i : Fin k, Complex.normSq (b i) := by
    unfold vecSqNorm rb; refine Finset.sum_congr rfl (fun i _ => Complex.sq_norm _)
  have hsum_le : ∑ i : Fin k, Complex.normSq (a i + b i) ≤ ∑ i : Fin k, (ra i + rb i) ^ 2 := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [← Complex.sq_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  have hcs := dotProd_le_vecNorm_mul ra rb
  have hexp : ∑ i : Fin k, (ra i + rb i) ^ 2 =
      vecSqNorm ra + vecSqNorm rb + 2 * dotProd ra rb := by
    unfold vecSqNorm dotProd
    rw [← Finset.sum_add_distrib]
    have hm : 2 * ∑ i : Fin k, ra i * rb i = ∑ i : Fin k, 2 * (ra i * rb i) :=
      Finset.mul_sum _ _ _
    rw [hm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have hra_r : vecSqNorm ra = (vecNorm ra) ^ 2 := by
    unfold vecNorm; rw [Real.sq_sqrt (vecSqNorm_nonneg _)]
  have hrb_r : vecSqNorm rb = (vecNorm rb) ^ 2 := by
    unfold vecNorm; rw [Real.sq_sqrt (vecSqNorm_nonneg _)]
  have hle_sq : ∑ i : Fin k, Complex.normSq (a i + b i) ≤ (vecNorm ra + vecNorm rb) ^ 2 := by
    calc
      ∑ i : Fin k, Complex.normSq (a i + b i) ≤ ∑ i : Fin k, (ra i + rb i) ^ 2 := hsum_le
      _ = vecSqNorm ra + vecSqNorm rb + 2 * dotProd ra rb := hexp
      _ ≤ (vecNorm ra) ^ 2 + (vecNorm rb) ^ 2 + 2 * (vecNorm ra * vecNorm rb) := by
          rw [← hra_r, ← hrb_r]; linarith
      _ = (vecNorm ra + vecNorm rb) ^ 2 := by ring
  have hrt := Real.sqrt_le_sqrt hle_sq
  rw [Real.sqrt_sq (add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))] at hrt
  unfold vecNorm at hrt
  rwa [hra_sq, hrb_sq] at hrt

lemma subList_add_cancel {n m₂ m₄ : ℕ} (X Y Z : WhitenedList n m₂ m₄) :
    stackNorm (subList X Z) ≤ stackNorm (subList X Y) + stackNorm (subList Y Z) := by
  let a2 : Fin (m₂ * 4) → ℂ := fun t =>
    let k : Fin m₂ := ⟨t.1 / 4, Nat.div_lt_of_lt_mul (by omega)⟩
    match t.1 % 4 with
    | 0 => (X.b2 k).val 0 0 - (Y.b2 k).val 0 0
    | 1 => (X.b2 k).val 0 1 - (Y.b2 k).val 0 1
    | 2 => (X.b2 k).val 1 0 - (Y.b2 k).val 1 0
    | _ => (X.b2 k).val 1 1 - (Y.b2 k).val 1 1
  -- Direct split into the `b2` sum (4 entries per block) and `b4` sum (16 entries per block)
  let N := m₂ * 4 + m₄ * 16
  let idx2 (k : Fin m₂) (i j : Fin 2) : Fin N :=
    ⟨k.1 * 4 + i.1 * 2 + j.1, by omega⟩
  let idx4 (k : Fin m₄) (i₁ i₂ j₁ j₂ : Fin 2) : Fin N :=
    ⟨m₂ * 4 + k.1 * 16 + i₁.1 * 8 + i₂.1 * 4 + j₁.1 * 2 + j₂.1, by omega⟩
  have _ := (idx2, idx4, a2)
  -- Instead of indexing bijections, apply the two-term Cauchy-Schwarz merge directly on the
  -- `b2` and `b4` parts using `minkowski_fin_complex` on flattened `Fin (m₂ * 4)` and
  -- flattened `Fin (m₄ * 16)`? Even simpler: combine two sums via `Fin (k₁ + k₂)`!
  have hmerge : ∀ {u₁ u₂ v₁ v₂ s₁ s₂ : ℝ},
      0 ≤ u₁ → 0 ≤ u₂ → 0 ≤ v₁ → 0 ≤ v₂ →
      s₁ ≤ (Real.sqrt u₁ + Real.sqrt v₁) ^ 2 →
      s₂ ≤ (Real.sqrt u₂ + Real.sqrt v₂) ^ 2 →
      Real.sqrt (s₁ + s₂) ≤ Real.sqrt (u₁ + u₂) + Real.sqrt (v₁ + v₂) := by
    intro u₁ u₂ v₁ v₂ s₁ s₂ hu1 hu2 hv1 hv2 h1 h2
    have hcs : Real.sqrt u₁ * Real.sqrt v₁ + Real.sqrt u₂ * Real.sqrt v₂ ≤
        Real.sqrt (u₁ + u₂) * Real.sqrt (v₁ + v₂) := by
      let x : Fin 2 → ℝ := fun i => if i = 0 then Real.sqrt u₁ else Real.sqrt u₂
      let y : Fin 2 → ℝ := fun i => if i = 0 then Real.sqrt v₁ else Real.sqrt v₂
      have hx0 : x 0 = Real.sqrt u₁ := by simp [x]
      have hx1 : x 1 = Real.sqrt u₂ := by simp [x]
      have hy0 : y 0 = Real.sqrt v₁ := by simp [y]
      have hy1 : y 1 = Real.sqrt v₂ := by simp [y]
      have hdp := dotProd_le_vecNorm_mul x y
      unfold dotProd vecNorm vecSqNorm at hdp
      simp only [Fin.sum_univ_two, Fin.isValue] at hdp
      rw [hx0, hx1, hy0, hy1, Real.sq_sqrt hu1, Real.sq_sqrt hu2,
        Real.sq_sqrt hv1, Real.sq_sqrt hv2] at hdp
      exact hdp
    have hsq : s₁ + s₂ ≤ (Real.sqrt (u₁ + u₂) + Real.sqrt (v₁ + v₂)) ^ 2 := by
      have he1 : (Real.sqrt u₁ + Real.sqrt v₁) ^ 2 =
          u₁ + v₁ + 2 * (Real.sqrt u₁ * Real.sqrt v₁) := by
        rw [add_sq, Real.sq_sqrt hu1, Real.sq_sqrt hv1]; ring
      have he2 : (Real.sqrt u₂ + Real.sqrt v₂) ^ 2 =
          u₂ + v₂ + 2 * (Real.sqrt u₂ * Real.sqrt v₂) := by
        rw [add_sq, Real.sq_sqrt hu2, Real.sq_sqrt hv2]; ring
      have he3 : (Real.sqrt (u₁ + u₂) + Real.sqrt (v₁ + v₂)) ^ 2 =
          (u₁ + u₂) + (v₁ + v₂) + 2 * (Real.sqrt (u₁ + u₂) * Real.sqrt (v₁ + v₂)) := by
        rw [add_sq, Real.sq_sqrt (add_nonneg hu1 hu2), Real.sq_sqrt (add_nonneg hv1 hv2)]; ring
      linarith
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hrt
  have h2_part : ∀ (P Q : WhitenedList n m₂ m₄),
      Real.sqrt (∑ k : Fin m₂, frobSq2C (fun i j => (P.b2 k).val i j - (Q.b2 k).val i j)) =
        Real.sqrt (∑ p : Fin m₂ × Fin 2 × Fin 2,
          Complex.normSq ((P.b2 p.1).val p.2.1 p.2.2 - (Q.b2 p.1).val p.2.1 p.2.2)) := by
    intro P Q
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Fintype.sum_prod_type]
    unfold frobSq2C
    simp only [Fin.sum_univ_two, Fin.isValue]
    ring
  have h4_part : ∀ (P Q : WhitenedList n m₂ m₄),
      Real.sqrt (∑ k : Fin m₄, frobSq4 (fun i₁ i₂ j₁ j₂ =>
        (P.b4 k).val i₁ i₂ j₁ j₂ - (Q.b4 k).val i₁ i₂ j₁ j₂)) =
        Real.sqrt (∑ p : Fin m₄ × Fin 2 × Fin 2 × Fin 2 × Fin 2,
          Complex.normSq ((P.b4 p.1).val p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 -
            (Q.b4 p.1).val p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) := by
    intro P Q
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    unfold frobSq4
    simp only [Fintype.sum_prod_type]
  have hmink_gen : ∀ {ι : Type} [Fintype ι] (f g : ι → ℂ),
      Real.sqrt (∑ i : ι, Complex.normSq (f i + g i)) ≤
        Real.sqrt (∑ i : ι, Complex.normSq (f i)) +
          Real.sqrt (∑ i : ι, Complex.normSq (g i)) := by
    intro ι _ f g
    let e := (Fintype.equivFin ι).symm
    have heq : ∀ h : ι → ℂ, ∑ i : ι, Complex.normSq (h i) =
        ∑ j : Fin (Fintype.card ι), Complex.normSq (h (e j)) :=
      fun h => (Fintype.sum_equiv e (fun j => Complex.normSq (h (e j)))
        (fun i => Complex.normSq (h i)) (fun _ => rfl)).symm
    rw [heq (fun i => f i + g i), heq f, heq g]
    exact minkowski_fin_complex (fun j => f (e j)) (fun j => g (e j))
  have hb2_le : ∑ k : Fin m₂, frobSq2C (fun i j => (X.b2 k).val i j - (Z.b2 k).val i j) ≤
      (Real.sqrt (∑ k : Fin m₂, frobSq2C (fun i j => (X.b2 k).val i j - (Y.b2 k).val i j)) +
        Real.sqrt (∑ k : Fin m₂, frobSq2C (fun i j => (Y.b2 k).val i j - (Z.b2 k).val i j))) ^
        2 := by
    have hsum : (∑ k : Fin m₂, frobSq2C (fun i j => (X.b2 k).val i j - (Z.b2 k).val i j)) =
        (Real.sqrt (∑ k : Fin m₂,
          frobSq2C (fun i j => (X.b2 k).val i j - (Z.b2 k).val i j))) ^ 2 := by
      rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => frobSq2C_nonneg _))]
    rw [hsum]
    apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
    rw [h2_part X Z, h2_part X Y, h2_part Y Z]
    have hfg : ∀ p : Fin m₂ × Fin 2 × Fin 2,
        ((X.b2 p.1).val p.2.1 p.2.2 - (Z.b2 p.1).val p.2.1 p.2.2) =
          ((X.b2 p.1).val p.2.1 p.2.2 - (Y.b2 p.1).val p.2.1 p.2.2) +
            ((Y.b2 p.1).val p.2.1 p.2.2 - (Z.b2 p.1).val p.2.1 p.2.2) := fun _ => by ring
    rw [Finset.sum_congr rfl (fun p _ => by rw [hfg p])]
    exact hmink_gen
      (fun p : Fin m₂ × Fin 2 × Fin 2 => (X.b2 p.1).val p.2.1 p.2.2 - (Y.b2 p.1).val p.2.1 p.2.2)
      (fun p : Fin m₂ × Fin 2 × Fin 2 =>
        (Y.b2 p.1).val p.2.1 p.2.2 - (Z.b2 p.1).val p.2.1 p.2.2)
  have hb4_nn : ∀ (P Q : WhitenedList n m₂ m₄),
      0 ≤ ∑ k : Fin m₄, frobSq4 (fun i₁ i₂ j₁ j₂ =>
        (P.b4 k).val i₁ i₂ j₁ j₂ - (Q.b4 k).val i₁ i₂ j₁ j₂) := fun P Q =>
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)))))
  have hb4_le : ∑ k : Fin m₄, frobSq4 (fun i₁ i₂ j₁ j₂ =>
        (X.b4 k).val i₁ i₂ j₁ j₂ - (Z.b4 k).val i₁ i₂ j₁ j₂) ≤
      (Real.sqrt (∑ k : Fin m₄, frobSq4 (fun i₁ i₂ j₁ j₂ =>
          (X.b4 k).val i₁ i₂ j₁ j₂ - (Y.b4 k).val i₁ i₂ j₁ j₂)) +
        Real.sqrt (∑ k : Fin m₄, frobSq4 (fun i₁ i₂ j₁ j₂ =>
          (Y.b4 k).val i₁ i₂ j₁ j₂ - (Z.b4 k).val i₁ i₂ j₁ j₂))) ^ 2 := by
    have hsum : (∑ k : Fin m₄, frobSq4 (fun i₁ i₂ j₁ j₂ =>
          (X.b4 k).val i₁ i₂ j₁ j₂ - (Z.b4 k).val i₁ i₂ j₁ j₂)) =
        (Real.sqrt (∑ k : Fin m₄, frobSq4 (fun i₁ i₂ j₁ j₂ =>
          (X.b4 k).val i₁ i₂ j₁ j₂ - (Z.b4 k).val i₁ i₂ j₁ j₂))) ^ 2 := by
      rw [Real.sq_sqrt (hb4_nn X Z)]
    rw [hsum]
    apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
    rw [h4_part X Z, h4_part X Y, h4_part Y Z]
    have hfg : ∀ p : Fin m₄ × Fin 2 × Fin 2 × Fin 2 × Fin 2,
        ((X.b4 p.1).val p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 -
          (Z.b4 p.1).val p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) =
        ((X.b4 p.1).val p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 -
          (Y.b4 p.1).val p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) +
        ((Y.b4 p.1).val p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 -
          (Z.b4 p.1).val p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := fun _ => by ring
    rw [Finset.sum_congr rfl (fun p _ => by rw [hfg p])]
    exact hmink_gen
      (fun p : Fin m₄ × Fin 2 × Fin 2 × Fin 2 × Fin 2 =>
        (X.b4 p.1).val p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 -
          (Y.b4 p.1).val p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (fun p : Fin m₄ × Fin 2 × Fin 2 × Fin 2 × Fin 2 =>
        (Y.b4 p.1).val p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 -
          (Z.b4 p.1).val p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  unfold stackNorm stackSqNorm subList
  exact hmerge (Finset.sum_nonneg (fun _ _ => frobSq2C_nonneg _)) (hb4_nn X Y)
    (Finset.sum_nonneg (fun _ _ => frobSq2C_nonneg _)) (hb4_nn Y Z) hb2_le hb4_le

lemma stackSqNorm_sub_eq_zero_iff {n m₂ m₄ : ℕ} (X Y : WhitenedList n m₂ m₄)
    (hmatch2 : ∀ k, (X.b2 k).fPos = (Y.b2 k).fPos ∧ (X.b2 k).fNeg = (Y.b2 k).fNeg)
    (hmatch4 : ∀ k, (X.b4 k).f₁ = (Y.b4 k).f₁ ∧ (X.b4 k).f₂ = (Y.b4 k).f₂ ∧
      (X.b4 k).g₁ = (Y.b4 k).g₁ ∧ (X.b4 k).g₂ = (Y.b4 k).g₂) :
    stackSqNorm (subList X Y) = 0 ↔ X = Y := by
  constructor
  · intro h0
    unfold stackSqNorm subList at h0
    have s2_nn : 0 ≤ ∑ k : Fin m₂,
        frobSq2C (fun i j => (X.b2 k).val i j - (Y.b2 k).val i j) :=
      Finset.sum_nonneg (fun _ _ => frobSq2C_nonneg _)
    have s4_nn : 0 ≤ ∑ k : Fin m₄, frobSq4 (fun i₁ i₂ j₁ j₂ =>
        (X.b4 k).val i₁ i₂ j₁ j₂ - (Y.b4 k).val i₁ i₂ j₁ j₂) :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)))))
    have h2 : ∑ k : Fin m₂, frobSq2C (fun i j => (X.b2 k).val i j - (Y.b2 k).val i j) = 0 := by
      linarith
    have h4 : ∑ k : Fin m₄, frobSq4 (fun i₁ i₂ j₁ j₂ =>
        (X.b4 k).val i₁ i₂ j₁ j₂ - (Y.b4 k).val i₁ i₂ j₁ j₂) = 0 := by
      linarith
    have h2k := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
      frobSq2C_nonneg (fun i j => (X.b2 k).val i j - (Y.b2 k).val i j))).mp h2
    have h4k := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by
      unfold frobSq4
      exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg
        (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)))))).mp h4
    cases X with | mk xb2 xb4 =>
    cases Y with | mk yb2 yb4 =>
    congr 1
    · funext k
      have hk := h2k k (Finset.mem_univ k)
      have hm := hmatch2 k
      dsimp only at hm hk
      unfold frobSq2C at hk
      have h00 : Complex.normSq ((xb2 k).val 0 0 - (yb2 k).val 0 0) = 0 := by
        linarith [Complex.normSq_nonneg ((xb2 k).val 0 0 - (yb2 k).val 0 0),
          Complex.normSq_nonneg ((xb2 k).val 0 1 - (yb2 k).val 0 1),
          Complex.normSq_nonneg ((xb2 k).val 1 0 - (yb2 k).val 1 0),
          Complex.normSq_nonneg ((xb2 k).val 1 1 - (yb2 k).val 1 1)]
      have h01 : Complex.normSq ((xb2 k).val 0 1 - (yb2 k).val 0 1) = 0 := by
        linarith [Complex.normSq_nonneg ((xb2 k).val 0 0 - (yb2 k).val 0 0),
          Complex.normSq_nonneg ((xb2 k).val 0 1 - (yb2 k).val 0 1),
          Complex.normSq_nonneg ((xb2 k).val 1 0 - (yb2 k).val 1 0),
          Complex.normSq_nonneg ((xb2 k).val 1 1 - (yb2 k).val 1 1)]
      have h10 : Complex.normSq ((xb2 k).val 1 0 - (yb2 k).val 1 0) = 0 := by
        linarith [Complex.normSq_nonneg ((xb2 k).val 0 0 - (yb2 k).val 0 0),
          Complex.normSq_nonneg ((xb2 k).val 0 1 - (yb2 k).val 0 1),
          Complex.normSq_nonneg ((xb2 k).val 1 0 - (yb2 k).val 1 0),
          Complex.normSq_nonneg ((xb2 k).val 1 1 - (yb2 k).val 1 1)]
      have h11 : Complex.normSq ((xb2 k).val 1 1 - (yb2 k).val 1 1) = 0 := by
        linarith [Complex.normSq_nonneg ((xb2 k).val 0 0 - (yb2 k).val 0 0),
          Complex.normSq_nonneg ((xb2 k).val 0 1 - (yb2 k).val 0 1),
          Complex.normSq_nonneg ((xb2 k).val 1 0 - (yb2 k).val 1 0),
          Complex.normSq_nonneg ((xb2 k).val 1 1 - (yb2 k).val 1 1)]
      have hval : (xb2 k).val = (yb2 k).val := by
        rw [mat2C_eq_iff]
        exact ⟨sub_eq_zero.mp (Complex.normSq_eq_zero.mp h00),
          sub_eq_zero.mp (Complex.normSq_eq_zero.mp h01),
          sub_eq_zero.mp (Complex.normSq_eq_zero.mp h10),
          sub_eq_zero.mp (Complex.normSq_eq_zero.mp h11)⟩
      have hm1 : (xb2 k).fPos = (yb2 k).fPos := hm.1
      have hm2 : (xb2 k).fNeg = (yb2 k).fNeg := hm.2
      cases hxk : xb2 k with | mk p1 n1 v1 =>
      cases hyk : yb2 k with | mk p2 n2 v2 =>
      rw [hxk, hyk] at hm1 hm2 hval
      dsimp only at hm1 hm2 hval
      subst hm1; subst hm2; subst hval; rfl
    · funext k
      have hk := h4k k (Finset.mem_univ k)
      have hm := hmatch4 k
      dsimp only at hm hk
      unfold frobSq4 at hk
      have hk1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
          Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))))).mp hk
      have hval : (xb4 k).val = (yb4 k).val := by
        funext i₁ i₂ j₁ j₂
        have hi₁ := hk1 i₁ (Finset.mem_univ i₁)
        have hk2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
          Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
            Complex.normSq_nonneg _)))).mp hi₁ i₂ (Finset.mem_univ i₂)
        have hk3 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
          Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))).mp hk2 j₁ (Finset.mem_univ j₁)
        have hk4 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
          Complex.normSq_nonneg _)).mp hk3 j₂ (Finset.mem_univ j₂)
        exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hk4)
      rcases hm with ⟨h1, h2, h3, h4'⟩
      cases hxk : xb4 k with | mk a1 a2 a3 a4 v1 =>
      cases hyk : yb4 k with | mk b1 b2 b3 b4 v2 =>
      rw [hxk, hyk] at h1 h2 h3 h4' hval
      dsimp only at h1 h2 h3 h4' hval
      subst h1; subst h2; subst h3; subst h4'; subst hval; rfl
  · rintro rfl
    unfold stackSqNorm subList
    have h2 : ∑ k : Fin m₂, frobSq2C (fun i j => (X.b2 k).val i j - (X.b2 k).val i j) = 0 := by
      refine Finset.sum_eq_zero (fun k _ => ?_)
      unfold frobSq2C
      simp only [sub_self, Complex.normSq_zero, add_zero]
    have h4 : ∑ k : Fin m₄, frobSq4 (fun i₁ i₂ j₁ j₂ =>
        (X.b4 k).val i₁ i₂ j₁ j₂ - (X.b4 k).val i₁ i₂ j₁ j₂) = 0 := by
      refine Finset.sum_eq_zero (fun k _ => ?_)
      unfold frobSq4
      simp only [sub_self, Complex.normSq_zero, Finset.sum_const_zero]
    rw [h2, h4, add_zero]

/-- Real 8-vector to 2x2 complex matrix isomorphism. -/
def real8ToMat2C (v : Fin 8 → ℝ) : Fin 2 → Fin 2 → ℂ :=
  mat2C ⟨v 0, v 1⟩ ⟨v 2, v 3⟩ ⟨v 4, v 5⟩ ⟨v 6, v 7⟩

lemma real8ToMat2C_mat2CToReal8 (M : Fin 2 → Fin 2 → ℂ) :
    real8ToMat2C (mat2CToReal8 M) = M := by
  rw [mat2C_eq_iff]
  unfold real8ToMat2C mat2CToReal8 mat2C
  refine ⟨Complex.ext rfl rfl, Complex.ext rfl rfl, Complex.ext rfl rfl, Complex.ext rfl rfl⟩

lemma continuous_sum_univ {X : Type*} [TopologicalSpace X] :
    ∀ {m : ℕ} (f : Fin m → X → ℝ), (∀ k, Continuous (f k)) →
      Continuous (fun x => ∑ k : Fin m, f k x)
  | 0, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact continuous_const
  | m + 1, f, hf => by
      have hrew : (fun x => ∑ k : Fin (m + 1), f k x) =
          (fun x => f 0 x + ∑ k : Fin m, f k.succ x) := by
        funext x; exact Fin.sum_univ_succ _
      rw [hrew]
      exact (hf 0).add (continuous_sum_univ (fun k => f k.succ) (fun k => hf k.succ))

lemma continuous_real8ToMat2C_entry {n : ℕ} (f : Fin n) (i j : Fin 2) :
    Continuous (fun u : Fin n → Fin 8 → ℝ => (real8ToMat2C (u f) i j).re) ∧
    Continuous (fun u : Fin n → Fin 8 → ℝ => (real8ToMat2C (u f) i j).im) := by
  have hcoord : ∀ idx : Fin 8, Continuous (fun u : Fin n → Fin 8 → ℝ => u f idx) := fun idx =>
    (continuous_apply idx).comp (continuous_apply f)
  rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
  · exact ⟨hcoord 0, hcoord 1⟩
  · exact ⟨hcoord 2, hcoord 3⟩
  · exact ⟨hcoord 4, hcoord 5⟩
  · exact ⟨hcoord 6, hcoord 7⟩

/-- **Claim H8 (Equation 67, Compactness Attainment & Complete Whitened Metric)**:
For any finite collection of 2nd and 4th order whitened tensor blocks on `n` vertices, the infimal
unitary-orbit distance `whitenedDist X Y = min_{U ∈ U(2)^n} ‖X - U • Y‖_stack`:
1. Attains its minimum at some `U₀ ∈ U(2)^n` by compactness of `U(2)^n`.
2. Satisfies nonnegativity, symmetry, the triangle inequality, and exact orbit separation
   (`d(X, Y) = 0 ↔ ∃ U ∈ U(2)^n, X = U • Y`). -/
noncomputable def whitenedDist {n m₂ m₄ : ℕ} (X Y : WhitenedList n m₂ m₄) : ℝ :=
  sInf { d : ℝ | ∃ U : Fin n → Fin 2 → Fin 2 → ℂ,
    (∀ f, IsUnitary2C (U f)) ∧ d = stackNorm (subList X (unitaryAction U Y)) }

/-- Attainment of `whitenedDist` on the compact unitary group `U(2)^n`. -/
lemma whitenedDist_attained {n m₂ m₄ : ℕ} (P_in Q_in : WhitenedList n m₂ m₄) :
    ∃ U₀ : Fin n → Fin 2 → Fin 2 → ℂ, (∀ f, IsUnitary2C (U₀ f)) ∧
      whitenedDist P_in Q_in = stackNorm (subList P_in (unitaryAction U₀ Q_in)) := by
  let USet : Set (Fin n → Fin 8 → ℝ) := { u | ∀ f, IsUnitary2C (real8ToMat2C (u f)) }
  let Box : Set (Fin n → Fin 8 → ℝ) :=
    Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1))
  have hBox_cpt : IsCompact Box :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  have hUSet_sub : USet ⊆ Box := by
    intro u hu f _ idx _
    have hUf := (hu f).1
    rw [mat2C_eq_iff] at hUf
    unfold cMatMul adjoint2C id2C mat2C at hUf
    simp only [Fin.sum_univ_two, Fin.isValue] at hUf
    have hc0 : Complex.normSq (real8ToMat2C (u f) 0 0) +
        Complex.normSq (real8ToMat2C (u f) 1 0) = 1 := by
      have h0 := congrArg Complex.re hUf.1
      have hns : ∀ z : ℂ, (starRingEnd ℂ z * z).re = Complex.normSq z := fun z => by
        have h : starRingEnd ℂ z * z = (Complex.normSq z : ℂ) := by rw [mul_comm, Complex.mul_conj]
        rw [h, Complex.ofReal_re]
      rw [Complex.add_re, hns, hns, Complex.one_re] at h0
      exact h0
    have hc1 : Complex.normSq (real8ToMat2C (u f) 0 1) +
        Complex.normSq (real8ToMat2C (u f) 1 1) = 1 := by
      have h1 := congrArg Complex.re hUf.2.2.2
      have hns : ∀ z : ℂ, (starRingEnd ℂ z * z).re = Complex.normSq z := fun z => by
        have h : starRingEnd ℂ z * z = (Complex.normSq z : ℂ) := by rw [mul_comm, Complex.mul_conj]
        rw [h, Complex.ofReal_re]
      rw [Complex.add_re, hns, hns, Complex.one_re] at h1
      exact h1
    have hsq1 : ∀ x : ℝ, x ^ 2 ≤ 1 → x ∈ Set.Icc (-1 : ℝ) 1 := fun x hx =>
      abs_le.mp ((sq_le_one_iff_abs_le_one x).mp hx)
    have hsq00 : (u f 0) ^ 2 ≤ 1 := by
      have : Complex.normSq (real8ToMat2C (u f) 0 0) ≤ 1 := by
        linarith [Complex.normSq_nonneg (real8ToMat2C (u f) 1 0)]
      unfold real8ToMat2C mat2C at this
      simp only [Complex.normSq_apply] at this
      nlinarith [sq_nonneg (u f 1)]
    have hsq01 : (u f 1) ^ 2 ≤ 1 := by
      have : Complex.normSq (real8ToMat2C (u f) 0 0) ≤ 1 := by
        linarith [Complex.normSq_nonneg (real8ToMat2C (u f) 1 0)]
      unfold real8ToMat2C mat2C at this
      simp only [Complex.normSq_apply] at this
      nlinarith [sq_nonneg (u f 0)]
    have hsq2 : (u f 2) ^ 2 ≤ 1 := by
      have : Complex.normSq (real8ToMat2C (u f) 0 1) ≤ 1 := by
        linarith [Complex.normSq_nonneg (real8ToMat2C (u f) 1 1)]
      unfold real8ToMat2C mat2C at this
      simp only [Complex.normSq_apply] at this
      nlinarith [sq_nonneg (u f 3)]
    have hsq3 : (u f 3) ^ 2 ≤ 1 := by
      have : Complex.normSq (real8ToMat2C (u f) 0 1) ≤ 1 := by
        linarith [Complex.normSq_nonneg (real8ToMat2C (u f) 1 1)]
      unfold real8ToMat2C mat2C at this
      simp only [Complex.normSq_apply] at this
      nlinarith [sq_nonneg (u f 2)]
    have hsq4 : (u f 4) ^ 2 ≤ 1 := by
      have : Complex.normSq (real8ToMat2C (u f) 1 0) ≤ 1 := by
        linarith [Complex.normSq_nonneg (real8ToMat2C (u f) 0 0)]
      unfold real8ToMat2C mat2C at this
      simp only [Complex.normSq_apply] at this
      nlinarith [sq_nonneg (u f 5)]
    have hsq5 : (u f 5) ^ 2 ≤ 1 := by
      have : Complex.normSq (real8ToMat2C (u f) 1 0) ≤ 1 := by
        linarith [Complex.normSq_nonneg (real8ToMat2C (u f) 0 0)]
      unfold real8ToMat2C mat2C at this
      simp only [Complex.normSq_apply] at this
      nlinarith [sq_nonneg (u f 4)]
    have hsq6 : (u f 6) ^ 2 ≤ 1 := by
      have : Complex.normSq (real8ToMat2C (u f) 1 1) ≤ 1 := by
        linarith [Complex.normSq_nonneg (real8ToMat2C (u f) 0 1)]
      unfold real8ToMat2C mat2C at this
      simp only [Complex.normSq_apply] at this
      nlinarith [sq_nonneg (u f 7)]
    have hsq7 : (u f 7) ^ 2 ≤ 1 := by
      have : Complex.normSq (real8ToMat2C (u f) 1 1) ≤ 1 := by
        linarith [Complex.normSq_nonneg (real8ToMat2C (u f) 0 1)]
      unfold real8ToMat2C mat2C at this
      simp only [Complex.normSq_apply] at this
      nlinarith [sq_nonneg (u f 6)]
    rcases fin8_eq idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsq1 _ hsq00
    · exact hsq1 _ hsq01
    · exact hsq1 _ hsq2
    · exact hsq1 _ hsq3
    · exact hsq1 _ hsq4
    · exact hsq1 _ hsq5
    · exact hsq1 _ hsq6
    · exact hsq1 _ hsq7
  have hcont_cprod : ∀ (f g : (Fin n → Fin 8 → ℝ) → ℝ) (h k : (Fin n → Fin 8 → ℝ) → ℝ),
      Continuous f → Continuous g → Continuous h → Continuous k →
      Continuous (fun u => f u * h u + (-1) * (g u * k u)) ∧
      Continuous (fun u => f u * k u + g u * h u) := by
    intro f g h k hf hg hh hk
    exact ⟨(hf.mul hh).add (continuous_const.mul (hg.mul hk)),
      (hf.mul hk).add (hg.mul hh)⟩
  have hUSet_closed : IsClosed USet := by
    have h_eq : USet = ⋂ (f : Fin n),
        { u | cMatMul (adjoint2C (real8ToMat2C (u f))) (real8ToMat2C (u f)) = id2C } ∩
        { u | cMatMul (real8ToMat2C (u f)) (adjoint2C (real8ToMat2C (u f))) = id2C } := by
      ext u; simp only [USet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]; rfl
    rw [h_eq]
    refine isClosed_iInter (fun f => ?_)
    have hcont_entry : ∀ (A B : (Fin n → Fin 8 → ℝ) → Fin 2 → Fin 2 → ℂ),
        (∀ i j, Continuous (fun u => (A u i j).re) ∧ Continuous (fun u => (A u i j).im)) →
        (∀ i j, Continuous (fun u => (B u i j).re) ∧ Continuous (fun u => (B u i j).im)) →
        ∀ i j, Continuous (fun u => (cMatMul (A u) (B u) i j).re) ∧
          Continuous (fun u => (cMatMul (A u) (B u) i j).im) := by
      intro A B hA hB i j
      have h0 := hcont_cprod _ _ _ _ (hA i 0).1 (hA i 0).2 (hB 0 j).1 (hB 0 j).2
      have h1 := hcont_cprod _ _ _ _ (hA i 1).1 (hA i 1).2 (hB 1 j).1 (hB 1 j).2
      have hre : (fun u => (cMatMul (A u) (B u) i j).re) =
          fun u => ((A u i 0).re * (B u 0 j).re + (-1) * ((A u i 0).im * (B u 0 j).im)) +
            ((A u i 1).re * (B u 1 j).re + (-1) * ((A u i 1).im * (B u 1 j).im)) := by
        funext u; unfold cMatMul; simp only [Fin.sum_univ_two, Fin.isValue,
          Complex.add_re, Complex.mul_re]; ring
      have him : (fun u => (cMatMul (A u) (B u) i j).im) =
          fun u => ((A u i 0).re * (B u 0 j).im + (A u i 0).im * (B u 0 j).re) +
            ((A u i 1).re * (B u 1 j).im + (A u i 1).im * (B u 1 j).re) := by
        funext u; unfold cMatMul; simp only [Fin.sum_univ_two, Fin.isValue,
          Complex.add_im, Complex.mul_im]
      rw [hre, him]
      exact ⟨h0.1.add h1.1, h0.2.add h1.2⟩
    have hU_c : ∀ i j, Continuous (fun u : Fin n → Fin 8 → ℝ => (real8ToMat2C (u f) i j).re) ∧
        Continuous (fun u : Fin n → Fin 8 → ℝ => (real8ToMat2C (u f) i j).im) :=
      continuous_real8ToMat2C_entry f
    have hUadj_c : ∀ i j, Continuous (fun u : Fin n → Fin 8 → ℝ =>
          (adjoint2C (real8ToMat2C (u f)) i j).re) ∧
        Continuous (fun u : Fin n → Fin 8 → ℝ =>
          (adjoint2C (real8ToMat2C (u f)) i j).im) := by
      intro i j
      unfold adjoint2C
      simp only [Complex.conj_re, Complex.conj_im]
      exact ⟨(hU_c j i).1, (hU_c j i).2.neg⟩
    have hclosed_id : ∀ (M : (Fin n → Fin 8 → ℝ) → Fin 2 → Fin 2 → ℂ),
        (∀ i j, Continuous (fun u => (M u i j).re) ∧ Continuous (fun u => (M u i j).im)) →
        IsClosed { u : Fin n → Fin 8 → ℝ | M u = id2C } := by
      intro M hM
      have hset : { u : Fin n → Fin 8 → ℝ | M u = id2C } =
          ⋂ i : Fin 2, ⋂ j : Fin 2,
            { u | (M u i j).re = (id2C i j).re } ∩ { u | (M u i j).im = (id2C i j).im } := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
        constructor
        · intro hu i j; rw [hu]; exact ⟨rfl, rfl⟩
        · intro hu
          funext i j
          exact Complex.ext (hu i j).1 (hu i j).2
      rw [hset]
      refine isClosed_iInter (fun i => isClosed_iInter (fun j => ?_))
      exact (isClosed_eq (hM i j).1 continuous_const).inter
        (isClosed_eq (hM i j).2 continuous_const)
    exact (hclosed_id _ (hcont_entry _ _ hUadj_c hU_c)).inter
      (hclosed_id _ (hcont_entry _ _ hU_c hUadj_c))
  have hUSet_cpt : IsCompact USet := hBox_cpt.of_isClosed_subset hUSet_closed hUSet_sub
  have hu_id_mem : (fun f => mat2CToReal8 id2C) ∈ USet := fun f => by
    rw [real8ToMat2C_mat2CToReal8]
    exact ⟨by rw [adjoint2C_id2C, cMatMul_id2C_left], by rw [adjoint2C_id2C, cMatMul_id2C_left]⟩
  have hmin_att : ∀ (P Q : WhitenedList n m₂ m₄),
      ∃ U₀ : Fin n → Fin 2 → Fin 2 → ℂ, (∀ f, IsUnitary2C (U₀ f)) ∧
        whitenedDist P Q = stackNorm (subList P (unitaryAction U₀ Q)) := by
    intro P Q
    let obj : (Fin n → Fin 8 → ℝ) → ℝ :=
      fun u => stackNorm (subList P (unitaryAction (fun f => real8ToMat2C (u f)) Q))
    have hcont_obj : Continuous obj := by
      -- Express each complex sub-entry in `subList P (unitaryAction (real8ToMat2C ∘ u) Q)`
      -- as a polynomial in `real8ToMat2C (u f)` entries; each term is continuous.
      have hc_mat2 : ∀ k (i j : Fin 2),
          Continuous (fun u : Fin n → Fin 8 → ℝ =>
            ((P.b2 k).val i j -
              ((unitaryAction (fun f => real8ToMat2C (u f)) Q).b2 k).val i j).re) ∧
          Continuous (fun u : Fin n → Fin 8 → ℝ =>
            ((P.b2 k).val i j -
              ((unitaryAction (fun f => real8ToMat2C (u f)) Q).b2 k).val i j).im) := by
        intro k i j
        have hU1 := continuous_real8ToMat2C_entry (Q.b2 k).fPos
        have hU2 : ∀ a b, Continuous (fun u : Fin n → Fin 8 → ℝ =>
            (adjoint2C (real8ToMat2C (u (Q.b2 k).fNeg)) a b).re) ∧
            Continuous (fun u : Fin n → Fin 8 → ℝ =>
              (adjoint2C (real8ToMat2C (u (Q.b2 k).fNeg)) a b).im) := by
          intro a b; unfold adjoint2C; simp only [Complex.conj_re, Complex.conj_im]
          exact ⟨(continuous_real8ToMat2C_entry (Q.b2 k).fNeg b a).1,
            (continuous_real8ToMat2C_entry (Q.b2 k).fNeg b a).2.neg⟩
        have hQ_c : ∀ a b, Continuous (fun _ : Fin n → Fin 8 → ℝ => ((Q.b2 k).val a b).re) ∧
            Continuous (fun _ : Fin n → Fin 8 → ℝ => ((Q.b2 k).val a b).im) :=
          fun _ _ => ⟨continuous_const, continuous_const⟩
        have hmul_c : ∀ (A B : (Fin n → Fin 8 → ℝ) → Fin 2 → Fin 2 → ℂ),
            (∀ a b, Continuous (fun u => (A u a b).re) ∧ Continuous (fun u => (A u a b).im)) →
            (∀ a b, Continuous (fun u => (B u a b).re) ∧ Continuous (fun u => (B u a b).im)) →
            ∀ a b, Continuous (fun u => (cMatMul (A u) (B u) a b).re) ∧
              Continuous (fun u => (cMatMul (A u) (B u) a b).im) := by
          intro A B hA hB a b
          have hr : (fun u => (cMatMul (A u) (B u) a b).re) = fun u =>
              ((A u a 0).re * (B u 0 b).re + (-1) * ((A u a 0).im * (B u 0 b).im)) +
              ((A u a 1).re * (B u 1 b).re + (-1) * ((A u a 1).im * (B u 1 b).im)) := by
            funext u; unfold cMatMul; simp only [Fin.sum_univ_two, Fin.isValue,
              Complex.add_re, Complex.mul_re]; ring
          have hi : (fun u => (cMatMul (A u) (B u) a b).im) = fun u =>
              ((A u a 0).re * (B u 0 b).im + (A u a 0).im * (B u 0 b).re) +
              ((A u a 1).re * (B u 1 b).im + (A u a 1).im * (B u 1 b).re) := by
            funext u; unfold cMatMul; simp only [Fin.sum_univ_two, Fin.isValue,
              Complex.add_im, Complex.mul_im]
          rw [hr, hi]
          have p0 := hcont_cprod _ _ _ _ (hA a 0).1 (hA a 0).2 (hB 0 b).1 (hB 0 b).2
          have p1 := hcont_cprod _ _ _ _ (hA a 1).1 (hA a 1).2 (hB 1 b).1 (hB 1 b).2
          exact ⟨p0.1.add p1.1, p0.2.add p1.2⟩
        have hact_c := hmul_c _ _ (fun a b => hU1 a b) (hmul_c _ _ hQ_c hU2) i j
        have hsub_re : (fun u : Fin n → Fin 8 → ℝ => ((P.b2 k).val i j -
            ((unitaryAction (fun f => real8ToMat2C (u f)) Q).b2 k).val i j).re) =
            fun u => ((P.b2 k).val i j).re +
              (-1) * (cMatMul (real8ToMat2C (u (Q.b2 k).fPos)) (cMatMul (Q.b2 k).val
                (adjoint2C (real8ToMat2C (u (Q.b2 k).fNeg)))) i j).re := by
          funext u; unfold unitaryAction; dsimp only; rw [Complex.sub_re]; ring
        have hsub_im : (fun u : Fin n → Fin 8 → ℝ => ((P.b2 k).val i j -
            ((unitaryAction (fun f => real8ToMat2C (u f)) Q).b2 k).val i j).im) =
            fun u => ((P.b2 k).val i j).im +
              (-1) * (cMatMul (real8ToMat2C (u (Q.b2 k).fPos)) (cMatMul (Q.b2 k).val
                (adjoint2C (real8ToMat2C (u (Q.b2 k).fNeg)))) i j).im := by
          funext u; unfold unitaryAction; dsimp only; rw [Complex.sub_im]; ring
        rw [hsub_re, hsub_im]
        exact ⟨continuous_const.add (continuous_const.mul hact_c.1),
          continuous_const.add (continuous_const.mul hact_c.2)⟩
      have hleg_c : ∀ (g : (Fin n → Fin 8 → ℝ) → Fin 2 → Fin 2 → ℂ)
          (hg : ∀ a b, Continuous (fun u => (g u a b).re) ∧ Continuous (fun u => (g u a b).im))
          (T : (Fin n → Fin 8 → ℝ) → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ)
          (hT : ∀ i₁ i₂ j₁ j₂, Continuous (fun u => (T u i₁ i₂ j₁ j₂).re) ∧
            Continuous (fun u => (T u i₁ i₂ j₁ j₂).im)),
          (∀ i₁ i₂ j₁ j₂, Continuous (fun u => (actLeg1 (g u) (T u) i₁ i₂ j₁ j₂).re) ∧
            Continuous (fun u => (actLeg1 (g u) (T u) i₁ i₂ j₁ j₂).im)) ∧
          (∀ i₁ i₂ j₁ j₂, Continuous (fun u => (actLeg2 (g u) (T u) i₁ i₂ j₁ j₂).re) ∧
            Continuous (fun u => (actLeg2 (g u) (T u) i₁ i₂ j₁ j₂).im)) ∧
          (∀ i₁ i₂ j₁ j₂, Continuous (fun u => (actLeg3Conj (g u) (T u) i₁ i₂ j₁ j₂).re) ∧
            Continuous (fun u => (actLeg3Conj (g u) (T u) i₁ i₂ j₁ j₂).im)) ∧
          (∀ i₁ i₂ j₁ j₂, Continuous (fun u => (actLeg4Conj (g u) (T u) i₁ i₂ j₁ j₂).re) ∧
            Continuous (fun u => (actLeg4Conj (g u) (T u) i₁ i₂ j₁ j₂).im)) := by
        intro g hg T hT
        refine ⟨fun i₁ i₂ j₁ j₂ => ?_, fun i₁ i₂ j₁ j₂ => ?_,
          fun i₁ i₂ j₁ j₂ => ?_, fun i₁ i₂ j₁ j₂ => ?_⟩
        · unfold actLeg1
          have p0 := hcont_cprod _ _ _ _ (hg i₁ 0).1 (hg i₁ 0).2
            (hT 0 i₂ j₁ j₂).1 (hT 0 i₂ j₁ j₂).2
          have p1 := hcont_cprod _ _ _ _ (hg i₁ 1).1 (hg i₁ 1).2
            (hT 1 i₂ j₁ j₂).1 (hT 1 i₂ j₁ j₂).2
          have hr : (fun u => (∑ p : Fin 2, g u i₁ p * T u p i₂ j₁ j₂).re) = fun u =>
              ((g u i₁ 0).re * (T u 0 i₂ j₁ j₂).re +
                (-1) * ((g u i₁ 0).im * (T u 0 i₂ j₁ j₂).im)) +
              ((g u i₁ 1).re * (T u 1 i₂ j₁ j₂).re +
                (-1) * ((g u i₁ 1).im * (T u 1 i₂ j₁ j₂).im)) := by
            funext u; simp only [Fin.sum_univ_two, Fin.isValue, Complex.add_re, Complex.mul_re]
            ring
          have hi : (fun u => (∑ p : Fin 2, g u i₁ p * T u p i₂ j₁ j₂).im) = fun u =>
              ((g u i₁ 0).re * (T u 0 i₂ j₁ j₂).im +
                (g u i₁ 0).im * (T u 0 i₂ j₁ j₂).re) +
              ((g u i₁ 1).re * (T u 1 i₂ j₁ j₂).im +
                (g u i₁ 1).im * (T u 1 i₂ j₁ j₂).re) := by
            funext u; simp only [Fin.sum_univ_two, Fin.isValue, Complex.add_im, Complex.mul_im]
          rw [hr, hi]; exact ⟨p0.1.add p1.1, p0.2.add p1.2⟩
        · unfold actLeg2
          have p0 := hcont_cprod _ _ _ _ (hg i₂ 0).1 (hg i₂ 0).2
            (hT i₁ 0 j₁ j₂).1 (hT i₁ 0 j₁ j₂).2
          have p1 := hcont_cprod _ _ _ _ (hg i₂ 1).1 (hg i₂ 1).2
            (hT i₁ 1 j₁ j₂).1 (hT i₁ 1 j₁ j₂).2
          have hr : (fun u => (∑ p : Fin 2, g u i₂ p * T u i₁ p j₁ j₂).re) = fun u =>
              ((g u i₂ 0).re * (T u i₁ 0 j₁ j₂).re +
                (-1) * ((g u i₂ 0).im * (T u i₁ 0 j₁ j₂).im)) +
              ((g u i₂ 1).re * (T u i₁ 1 j₁ j₂).re +
                (-1) * ((g u i₂ 1).im * (T u i₁ 1 j₁ j₂).im)) := by
            funext u; simp only [Fin.sum_univ_two, Fin.isValue, Complex.add_re, Complex.mul_re]
            ring
          have hi : (fun u => (∑ p : Fin 2, g u i₂ p * T u i₁ p j₁ j₂).im) = fun u =>
              ((g u i₂ 0).re * (T u i₁ 0 j₁ j₂).im +
                (g u i₂ 0).im * (T u i₁ 0 j₁ j₂).re) +
              ((g u i₂ 1).re * (T u i₁ 1 j₁ j₂).im +
                (g u i₂ 1).im * (T u i₁ 1 j₁ j₂).re) := by
            funext u; simp only [Fin.sum_univ_two, Fin.isValue, Complex.add_im, Complex.mul_im]
          rw [hr, hi]; exact ⟨p0.1.add p1.1, p0.2.add p1.2⟩
        · unfold actLeg3Conj
          have p0 := hcont_cprod _ _ _ _ (hg j₁ 0).1
            ((continuous_const (y := (-1 : ℝ))).mul (hg j₁ 0).2)
            (hT i₁ i₂ 0 j₂).1 (hT i₁ i₂ 0 j₂).2
          have p1 := hcont_cprod _ _ _ _ (hg j₁ 1).1
            ((continuous_const (y := (-1 : ℝ))).mul (hg j₁ 1).2)
            (hT i₁ i₂ 1 j₂).1 (hT i₁ i₂ 1 j₂).2
          have hr : (fun u => (∑ q : Fin 2, starRingEnd ℂ (g u j₁ q) * T u i₁ i₂ q j₂).re) =
              fun u =>
              ((g u j₁ 0).re * (T u i₁ i₂ 0 j₂).re +
                (-1) * (((-1) * (g u j₁ 0).im) * (T u i₁ i₂ 0 j₂).im)) +
              ((g u j₁ 1).re * (T u i₁ i₂ 1 j₂).re +
                (-1) * (((-1) * (g u j₁ 1).im) * (T u i₁ i₂ 1 j₂).im)) := by
            funext u; simp only [Fin.sum_univ_two, Fin.isValue, Complex.add_re, Complex.mul_re,
              Complex.conj_re, Complex.conj_im]; ring
          have hi : (fun u => (∑ q : Fin 2, starRingEnd ℂ (g u j₁ q) * T u i₁ i₂ q j₂).im) =
              fun u =>
              ((g u j₁ 0).re * (T u i₁ i₂ 0 j₂).im +
                ((-1) * (g u j₁ 0).im) * (T u i₁ i₂ 0 j₂).re) +
              ((g u j₁ 1).re * (T u i₁ i₂ 1 j₂).im +
                ((-1) * (g u j₁ 1).im) * (T u i₁ i₂ 1 j₂).re) := by
            funext u; simp only [Fin.sum_univ_two, Fin.isValue, Complex.add_im, Complex.mul_im,
              Complex.conj_re, Complex.conj_im]; ring
          rw [hr, hi]; exact ⟨p0.1.add p1.1, p0.2.add p1.2⟩
        · unfold actLeg4Conj
          have p0 := hcont_cprod _ _ _ _ (hg j₂ 0).1
            ((continuous_const (y := (-1 : ℝ))).mul (hg j₂ 0).2)
            (hT i₁ i₂ j₁ 0).1 (hT i₁ i₂ j₁ 0).2
          have p1 := hcont_cprod _ _ _ _ (hg j₂ 1).1
            ((continuous_const (y := (-1 : ℝ))).mul (hg j₂ 1).2)
            (hT i₁ i₂ j₁ 1).1 (hT i₁ i₂ j₁ 1).2
          have hr : (fun u => (∑ q : Fin 2, starRingEnd ℂ (g u j₂ q) * T u i₁ i₂ j₁ q).re) =
              fun u =>
              ((g u j₂ 0).re * (T u i₁ i₂ j₁ 0).re +
                (-1) * (((-1) * (g u j₂ 0).im) * (T u i₁ i₂ j₁ 0).im)) +
              ((g u j₂ 1).re * (T u i₁ i₂ j₁ 1).re +
                (-1) * (((-1) * (g u j₂ 1).im) * (T u i₁ i₂ j₁ 1).im)) := by
            funext u; simp only [Fin.sum_univ_two, Fin.isValue, Complex.add_re, Complex.mul_re,
              Complex.conj_re, Complex.conj_im]; ring
          have hi : (fun u => (∑ q : Fin 2, starRingEnd ℂ (g u j₂ q) * T u i₁ i₂ j₁ q).im) =
              fun u =>
              ((g u j₂ 0).re * (T u i₁ i₂ j₁ 0).im +
                ((-1) * (g u j₂ 0).im) * (T u i₁ i₂ j₁ 0).re) +
              ((g u j₂ 1).re * (T u i₁ i₂ j₁ 1).im +
                ((-1) * (g u j₂ 1).im) * (T u i₁ i₂ j₁ 1).re) := by
            funext u; simp only [Fin.sum_univ_two, Fin.isValue, Complex.add_im, Complex.mul_im,
              Complex.conj_re, Complex.conj_im]; ring
          rw [hr, hi]; exact ⟨p0.1.add p1.1, p0.2.add p1.2⟩
      have hcont_ns : ∀ (z : (Fin n → Fin 8 → ℝ) → ℂ),
          Continuous (fun u => (z u).re) → Continuous (fun u => (z u).im) →
          Continuous (fun u => Complex.normSq (z u)) := by
        intro z hzr hzi
        have hrew : (fun u => Complex.normSq (z u)) =
            fun u => (z u).re * (z u).re + (z u).im * (z u).im := by
          funext u; simp only [Complex.normSq_apply]
        rw [hrew]; exact (hzr.mul hzr).add (hzi.mul hzi)
      have hcont_b2 : Continuous (fun u : Fin n → Fin 8 → ℝ =>
          ∑ k : Fin m₂, frobSq2C (fun i j => (P.b2 k).val i j -
            ((unitaryAction (fun f => real8ToMat2C (u f)) Q).b2 k).val i j)) := by
        refine continuous_sum_univ _ (fun k => ?_)
        unfold frobSq2C
        have c00 := hcont_ns _ (hc_mat2 k 0 0).1 (hc_mat2 k 0 0).2
        have c01 := hcont_ns _ (hc_mat2 k 0 1).1 (hc_mat2 k 0 1).2
        have c10 := hcont_ns _ (hc_mat2 k 1 0).1 (hc_mat2 k 1 0).2
        have c11 := hcont_ns _ (hc_mat2 k 1 1).1 (hc_mat2 k 1 1).2
        exact ((c00.add c01).add c10).add c11
      have hcont_b4 : Continuous (fun u : Fin n → Fin 8 → ℝ =>
          ∑ k : Fin m₄, frobSq4 (fun i₁ i₂ j₁ j₂ => (P.b4 k).val i₁ i₂ j₁ j₂ -
            ((unitaryAction (fun f => real8ToMat2C (u f)) Q).b4 k).val i₁ i₂ j₁ j₂)) := by
        refine continuous_sum_univ _ (fun k => ?_)
        have hT0 : ∀ i₁ i₂ j₁ j₂, Continuous (fun _ : Fin n → Fin 8 → ℝ =>
              ((Q.b4 k).val i₁ i₂ j₁ j₂).re) ∧
            Continuous (fun _ : Fin n → Fin 8 → ℝ => ((Q.b4 k).val i₁ i₂ j₁ j₂).im) :=
          fun _ _ _ _ => ⟨continuous_const, continuous_const⟩
        have ht4 := (hleg_c _ (continuous_real8ToMat2C_entry (Q.b4 k).g₂) _ hT0).2.2.2
        have ht3 := (hleg_c _ (continuous_real8ToMat2C_entry (Q.b4 k).g₁) _ ht4).2.2.1
        have ht2 := (hleg_c _ (continuous_real8ToMat2C_entry (Q.b4 k).f₂) _ ht3).2.1
        have ht1 := (hleg_c _ (continuous_real8ToMat2C_entry (Q.b4 k).f₁) _ ht2).1
        unfold frobSq4
        refine continuous_sum_univ _ (fun i₁ => continuous_sum_univ _ (fun i₂ =>
          continuous_sum_univ _ (fun j₁ => continuous_sum_univ _ (fun j₂ => ?_))))
        have hsub_re : (fun u : Fin n → Fin 8 → ℝ => ((P.b4 k).val i₁ i₂ j₁ j₂ -
            ((unitaryAction (fun f => real8ToMat2C (u f)) Q).b4 k).val i₁ i₂ j₁ j₂).re) =
            fun u => ((P.b4 k).val i₁ i₂ j₁ j₂).re +
              (-1) * (actBlock4 (real8ToMat2C (u (Q.b4 k).f₁))
                (real8ToMat2C (u (Q.b4 k).f₂)) (real8ToMat2C (u (Q.b4 k).g₁))
                (real8ToMat2C (u (Q.b4 k).g₂)) (Q.b4 k).val i₁ i₂ j₁ j₂).re := by
          funext u; unfold unitaryAction; dsimp only; rw [Complex.sub_re]; ring
        have hsub_im : (fun u : Fin n → Fin 8 → ℝ => ((P.b4 k).val i₁ i₂ j₁ j₂ -
            ((unitaryAction (fun f => real8ToMat2C (u f)) Q).b4 k).val i₁ i₂ j₁ j₂).im) =
            fun u => ((P.b4 k).val i₁ i₂ j₁ j₂).im +
              (-1) * (actBlock4 (real8ToMat2C (u (Q.b4 k).f₁))
                (real8ToMat2C (u (Q.b4 k).f₂)) (real8ToMat2C (u (Q.b4 k).g₁))
                (real8ToMat2C (u (Q.b4 k).g₂)) (Q.b4 k).val i₁ i₂ j₁ j₂).im := by
          funext u; unfold unitaryAction; dsimp only; rw [Complex.sub_im]; ring
        refine hcont_ns _ ?_ ?_
        · rw [hsub_re]
          exact continuous_const.add (continuous_const.mul (ht1 i₁ i₂ j₁ j₂).1)
        · rw [hsub_im]
          exact continuous_const.add (continuous_const.mul (ht1 i₁ i₂ j₁ j₂).2)
      have hobj_rew : obj = fun u => Real.sqrt
          ((∑ k : Fin m₂, frobSq2C (fun i j => (P.b2 k).val i j -
              ((unitaryAction (fun f => real8ToMat2C (u f)) Q).b2 k).val i j)) +
            (∑ k : Fin m₄, frobSq4 (fun i₁ i₂ j₁ j₂ => (P.b4 k).val i₁ i₂ j₁ j₂ -
              ((unitaryAction (fun f => real8ToMat2C (u f)) Q).b4 k).val i₁ i₂ j₁ j₂))) := rfl
      rw [hobj_rew]
      exact Real.continuous_sqrt.comp (hcont_b2.add hcont_b4)
    obtain ⟨u₀, hu₀, hmin⟩ :=
      hUSet_cpt.exists_isMinOn ⟨fun _ => mat2CToReal8 id2C, hu_id_mem⟩ hcont_obj.continuousOn
    refine ⟨fun f => real8ToMat2C (u₀ f), hu₀, ?_⟩
    unfold whitenedDist
    apply le_antisymm
    · exact csInf_le ⟨0, by rintro d ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _⟩
        ⟨fun f => real8ToMat2C (u₀ f), hu₀, rfl⟩
    · refine le_csInf ?_ ?_
      · exact ⟨obj u₀, ⟨fun f => real8ToMat2C (u₀ f), hu₀, rfl⟩⟩
      · rintro d ⟨U, hU, rfl⟩
        have hu_mem : (fun f => mat2CToReal8 (U f)) ∈ USet := fun f => by
          rw [real8ToMat2C_mat2CToReal8]; exact hU f
        have hU_eq : (fun f => real8ToMat2C (mat2CToReal8 (U f))) = U := by
          funext f; exact real8ToMat2C_mat2CToReal8 (U f)
        have hle := hmin hu_mem
        change obj u₀ ≤ obj (fun f => mat2CToReal8 (U f)) at hle
        unfold obj at hle
        rwa [hU_eq] at hle
  exact hmin_att P_in Q_in

/-- **Claim H8 (Metric & Equivariance Theorem for `d(X, Y)`)**:
On matched whitened moment lists, `whitenedDist` satisfies attainment by an exact unitary gauge,
nonnegativity, symmetry, triangle inequality (when `(Y, Z)` match), and zero iff exact unitary
equivalence. -/
theorem h8_whitened_distance_metric {n m₂ m₄ : ℕ} (X Y Z : WhitenedList n m₂ m₄)
    (hXY2 : ∀ k, (X.b2 k).fPos = (Y.b2 k).fPos ∧ (X.b2 k).fNeg = (Y.b2 k).fNeg)
    (hXY4 : ∀ k, (X.b4 k).f₁ = (Y.b4 k).f₁ ∧ (X.b4 k).f₂ = (Y.b4 k).f₂ ∧
      (X.b4 k).g₁ = (Y.b4 k).g₁ ∧ (X.b4 k).g₂ = (Y.b4 k).g₂) :
    (∃ U₀ : Fin n → Fin 2 → Fin 2 → ℂ, (∀ f, IsUnitary2C (U₀ f)) ∧
      whitenedDist X Y = stackNorm (subList X (unitaryAction U₀ Y))) ∧
    0 ≤ whitenedDist X Y ∧
    whitenedDist X Y = whitenedDist Y X ∧
    ((∀ k, (Y.b2 k).fPos = (Z.b2 k).fPos ∧ (Y.b2 k).fNeg = (Z.b2 k).fNeg) →
      (∀ k, (Y.b4 k).f₁ = (Z.b4 k).f₁ ∧ (Y.b4 k).f₂ = (Z.b4 k).f₂ ∧
        (Y.b4 k).g₁ = (Z.b4 k).g₁ ∧ (Y.b4 k).g₂ = (Z.b4 k).g₂) →
      whitenedDist X Z ≤ whitenedDist X Y + whitenedDist Y Z) ∧
    (whitenedDist X Y = 0 ↔
      ∃ U : Fin n → Fin 2 → Fin 2 → ℂ, (∀ f, IsUnitary2C (U f)) ∧ X = unitaryAction U Y) := by
  obtain ⟨U₀, hU₀, hd_eq⟩ := whitenedDist_attained X Y
  refine ⟨⟨U₀, hU₀, hd_eq⟩, ?_, ?_, ?_, ?_⟩
  · rw [hd_eq]; exact Real.sqrt_nonneg _
  · obtain ⟨V₀, hV₀, hd_symm⟩ := whitenedDist_attained Y X
    apply le_antisymm
    · rw [hd_symm]
      let Vinv : Fin n → Fin 2 → Fin 2 → ℂ := fun f => adjoint2C (V₀ f)
      have hVinv : ∀ f, IsUnitary2C (Vinv f) := fun f => isUnitary2C_adjoint2C (hV₀ f)
      have hdist_le : whitenedDist X Y ≤ stackNorm (subList X (unitaryAction Vinv Y)) := by
        unfold whitenedDist
        exact csInf_le ⟨0, by rintro d ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _⟩
          ⟨Vinv, hVinv, rfl⟩
      have heq_norm : stackNorm (subList X (unitaryAction Vinv Y)) =
          stackNorm (subList Y (unitaryAction V₀ X)) := by
        rw [← stackNorm_unitary V₀ hV₀ (subList X (unitaryAction Vinv Y)),
          ← unitaryAction_sub V₀ X (unitaryAction Vinv Y) hXY2 hXY4, ← unitaryAction_mul]
        have hid_act : (fun f => cMatMul (V₀ f) (Vinv f)) = fun _ => id2C := by
          funext f; exact (hV₀ f).2
        rw [hid_act, unitaryAction_id]
        unfold stackNorm
        rw [stackSqNorm_sub_symm]
      rwa [← heq_norm]
    · rw [hd_eq]
      let Uinv : Fin n → Fin 2 → Fin 2 → ℂ := fun f => adjoint2C (U₀ f)
      have hUinv : ∀ f, IsUnitary2C (Uinv f) := fun f => isUnitary2C_adjoint2C (hU₀ f)
      have hdist_le : whitenedDist Y X ≤ stackNorm (subList Y (unitaryAction Uinv X)) := by
        unfold whitenedDist
        exact csInf_le ⟨0, by rintro d ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _⟩
          ⟨Uinv, hUinv, rfl⟩
      have heq_norm : stackNorm (subList Y (unitaryAction Uinv X)) =
          stackNorm (subList X (unitaryAction U₀ Y)) := by
        rw [← stackNorm_unitary U₀ hU₀ (subList Y (unitaryAction Uinv X)),
          ← unitaryAction_sub U₀ Y (unitaryAction Uinv X)
            (fun k => ⟨(hXY2 k).1.symm, (hXY2 k).2.symm⟩)
            (fun k => ⟨(hXY4 k).1.symm, (hXY4 k).2.1.symm, (hXY4 k).2.2.1.symm,
              (hXY4 k).2.2.2.symm⟩), ← unitaryAction_mul]
        have hid_act : (fun f => cMatMul (U₀ f) (Uinv f)) = fun _ => id2C := by
          funext f; exact (hU₀ f).2
        rw [hid_act, unitaryAction_id]
        unfold stackNorm
        rw [stackSqNorm_sub_symm]
      rwa [← heq_norm]
  · intro hYZ2 hYZ4
    obtain ⟨U₁, hU₁, hd1⟩ := whitenedDist_attained X Y
    obtain ⟨U₂, hU₂, hd2⟩ := whitenedDist_attained Y Z
    let U₁₂ : Fin n → Fin 2 → Fin 2 → ℂ := fun f => cMatMul (U₁ f) (U₂ f)
    have hU₁₂ : ∀ f, IsUnitary2C (U₁₂ f) := fun f => isUnitary2C_cMatMul (hU₁ f) (hU₂ f)
    have hdist_le : whitenedDist X Z ≤ stackNorm (subList X (unitaryAction U₁₂ Z)) := by
      unfold whitenedDist
      exact csInf_le ⟨0, by rintro d ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _⟩ ⟨U₁₂, hU₁₂, rfl⟩
    have htri := subList_add_cancel X (unitaryAction U₁ Y) (unitaryAction U₁₂ Z)
    have hmid : stackNorm (subList (unitaryAction U₁ Y) (unitaryAction U₁₂ Z)) =
        stackNorm (subList Y (unitaryAction U₂ Z)) := by
      have hrew : unitaryAction U₁₂ Z = unitaryAction U₁ (unitaryAction U₂ Z) :=
        unitaryAction_mul U₁ U₂ Z
      rw [hrew, unitaryAction_sub U₁ Y (unitaryAction U₂ Z) hYZ2 hYZ4, stackNorm_unitary U₁ hU₁]
    rw [hd1, hd2]
    exact hdist_le.trans (by rw [← hmid]; exact htri)
  · constructor
    · intro h0
      rw [h0] at hd_eq
      have hsq0 : stackSqNorm (subList X (unitaryAction U₀ Y)) = 0 := by
        have hsqrt := congrArg (fun x => x ^ 2) hd_eq.symm
        rw [zero_pow (by omega)] at hsqrt
        unfold stackNorm at hsqrt
        rwa [Real.sq_sqrt (stackSqNorm_nonneg _)] at hsqrt
      have hm2 : ∀ k, (X.b2 k).fPos = ((unitaryAction U₀ Y).b2 k).fPos ∧
          (X.b2 k).fNeg = ((unitaryAction U₀ Y).b2 k).fNeg := hXY2
      have hm4 : ∀ k, (X.b4 k).f₁ = ((unitaryAction U₀ Y).b4 k).f₁ ∧
          (X.b4 k).f₂ = ((unitaryAction U₀ Y).b4 k).f₂ ∧
          (X.b4 k).g₁ = ((unitaryAction U₀ Y).b4 k).g₁ ∧
          (X.b4 k).g₂ = ((unitaryAction U₀ Y).b4 k).g₂ := hXY4
      exact ⟨U₀, hU₀, (stackSqNorm_sub_eq_zero_iff X (unitaryAction U₀ Y) hm2 hm4).mp hsq0⟩
    · rintro ⟨U, hU, rfl⟩
      apply le_antisymm
      · unfold whitenedDist
        have hzero : stackNorm (subList (unitaryAction U Y) (unitaryAction U Y)) = 0 := by
          unfold stackNorm
          have hsq : stackSqNorm (subList (unitaryAction U Y) (unitaryAction U Y)) = 0 :=
            (stackSqNorm_sub_eq_zero_iff _ _ (fun _ => ⟨rfl, rfl⟩)
              (fun _ => ⟨rfl, rfl, rfl, rfl⟩)).mpr rfl
          rw [hsq, Real.sqrt_zero]
        refine (csInf_le ⟨0, by rintro d ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _⟩ ?_).trans
          hzero.le
        exact ⟨U, hU, rfl⟩
      · rw [hd_eq]; exact Real.sqrt_nonneg _
/-- Squared diagonal operator scaling bound on 2x2 matrices. -/
lemma frobSq2C_diag_sandwich_le (d₁ d₂ e₁ e₂ M₁ M₂ : ℝ) (_hM1 : 0 ≤ M₁) (_hM2 : 0 ≤ M₂)
    (hd₁ : |d₁| ≤ M₁) (hd₂ : |d₂| ≤ M₁) (he₁ : |e₁| ≤ M₂) (he₂ : |e₂| ≤ M₂)
    (A : Fin 2 → Fin 2 → ℂ) :
    frobSq2C (cMatMul (diag2C (d₁ : ℂ) (d₂ : ℂ))
      (cMatMul A (diag2C (e₁ : ℂ) (e₂ : ℂ)))) ≤ (M₁ * M₂) ^ 2 * frobSq2C A := by
  have hsq : ∀ (x y : ℝ) (z : ℂ), |x| ≤ M₁ → |y| ≤ M₂ →
      Complex.normSq ((x : ℂ) * z * (y : ℂ)) ≤ (M₁ * M₂) ^ 2 * Complex.normSq z := by
    intro x y z hx hy
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal]
    have hx2 : x * x ≤ M₁ ^ 2 := by
      have : x ^ 2 ≤ M₁ ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
      linarith [sq x]
    have hy2 : y * y ≤ M₂ ^ 2 := by
      have : y ^ 2 ≤ M₂ ^ 2 := by rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
      linarith [sq y]
    have hxy : (x * x) * (y * y) ≤ (M₁ * M₂) ^ 2 := by
      have := mul_le_mul hx2 hy2 (mul_self_nonneg y) (sq_nonneg M₁)
      linarith
    have hns := Complex.normSq_nonneg z
    calc
      x * x * Complex.normSq z * (y * y) = ((x * x) * (y * y)) * Complex.normSq z := by ring
      _ ≤ (M₁ * M₂) ^ 2 * Complex.normSq z := mul_le_mul_of_nonneg_right hxy hns
  have hrew : cMatMul (diag2C (d₁ : ℂ) (d₂ : ℂ)) (cMatMul A (diag2C (e₁ : ℂ) (e₂ : ℂ))) =
      mat2C ((d₁ : ℂ) * A 0 0 * (e₁ : ℂ)) ((d₁ : ℂ) * A 0 1 * (e₂ : ℂ))
        ((d₂ : ℂ) * A 1 0 * (e₁ : ℂ)) ((d₂ : ℂ) * A 1 1 * (e₂ : ℂ)) := by
    rw [mat2C_eq_iff]
    unfold cMatMul diag2C mat2C
    simp only [Fin.sum_univ_two, Fin.isValue]
    refine ⟨by ring, by ring, by ring, by ring⟩
  rw [hrew]
  unfold frobSq2C mat2C
  have h00 := hsq d₁ e₁ (A 0 0) hd₁ he₁
  have h01 := hsq d₁ e₂ (A 0 1) hd₁ he₂
  have h10 := hsq d₂ e₁ (A 1 0) hd₂ he₁
  have h11 := hsq d₂ e₂ (A 1 1) hd₂ he₂
  linarith

/-- Positive Hermitian diagonalization `S = Q diag(eig 0, eig 1) Qᴴ` with lower eigenvalue bound. -/
structure PosDiag2C (a : ℝ) where
  Q : Fin 2 → Fin 2 → ℂ
  hQ : IsUnitary2C Q
  eig : Fin 2 → ℝ
  heig : ∀ i, Real.sqrt a ≤ eig i

/-- Matrix reconstructed from a `PosDiag2C`. -/
def PosDiag2C.toMat {a : ℝ} (P : PosDiag2C a) : Fin 2 → Fin 2 → ℂ :=
  cMatMul P.Q (cMatMul (diag2C (P.eig 0 : ℂ) (P.eig 1 : ℂ)) (adjoint2C P.Q))

/-- Inverse matrix reconstructed from a `PosDiag2C`. -/
noncomputable def PosDiag2C.invMat {a : ℝ} (P : PosDiag2C a) : Fin 2 → Fin 2 → ℂ :=
  cMatMul P.Q (cMatMul (diag2C (1 / (P.eig 0 : ℂ)) (1 / (P.eig 1 : ℂ))) (adjoint2C P.Q))

lemma PosDiag2C.mul_invMat {a : ℝ} (ha : 0 < a) (P : PosDiag2C a) :
    cMatMul P.toMat P.invMat = id2C := by
  have he0 : (P.eig 0 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le (Real.sqrt_pos.mpr ha) (P.heig 0)).ne'
  have he1 : (P.eig 1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le (Real.sqrt_pos.mpr ha) (P.heig 1)).ne'
  unfold PosDiag2C.toMat PosDiag2C.invMat
  calc
    cMatMul (cMatMul P.Q (cMatMul (diag2C (P.eig 0 : ℂ) (P.eig 1 : ℂ)) (adjoint2C P.Q)))
        (cMatMul P.Q (cMatMul (diag2C (1 / (P.eig 0 : ℂ)) (1 / (P.eig 1 : ℂ))) (adjoint2C P.Q)))
        = cMatMul P.Q (cMatMul (cMatMul (diag2C (P.eig 0 : ℂ) (P.eig 1 : ℂ))
            (cMatMul (cMatMul (adjoint2C P.Q) P.Q)
              (diag2C (1 / (P.eig 0 : ℂ)) (1 / (P.eig 1 : ℂ))))) (adjoint2C P.Q)) := by
          simp only [cMatMul_assoc]
    _ = cMatMul P.Q (cMatMul id2C (adjoint2C P.Q)) := by
          rw [P.hQ.1, cMatMul_id2C_left]
          have hdiag : cMatMul (diag2C (P.eig 0 : ℂ) (P.eig 1 : ℂ))
              (diag2C (1 / (P.eig 0 : ℂ)) (1 / (P.eig 1 : ℂ))) = id2C := by
            rw [mat2C_eq_iff]; unfold cMatMul diag2C id2C mat2C
            simp only [Fin.sum_univ_two, Fin.isValue]
            refine ⟨by field_simp [he0]; ring, by ring, by ring, by field_simp [he1]; ring⟩
          rw [hdiag]
    _ = id2C := by rw [cMatMul_id2C_left, P.hQ.2]

lemma PosDiag2C.invMat_mul {a : ℝ} (ha : 0 < a) (P : PosDiag2C a) :
    cMatMul P.invMat P.toMat = id2C := by
  have he0 : (P.eig 0 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le (Real.sqrt_pos.mpr ha) (P.heig 0)).ne'
  have he1 : (P.eig 1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le (Real.sqrt_pos.mpr ha) (P.heig 1)).ne'
  unfold PosDiag2C.toMat PosDiag2C.invMat
  calc
    cMatMul (cMatMul P.Q (cMatMul (diag2C (1 / (P.eig 0 : ℂ)) (1 / (P.eig 1 : ℂ)))
        (adjoint2C P.Q)))
        (cMatMul P.Q (cMatMul (diag2C (P.eig 0 : ℂ) (P.eig 1 : ℂ)) (adjoint2C P.Q)))
        = cMatMul P.Q (cMatMul (cMatMul (diag2C (1 / (P.eig 0 : ℂ)) (1 / (P.eig 1 : ℂ)))
            (cMatMul (cMatMul (adjoint2C P.Q) P.Q)
              (diag2C (P.eig 0 : ℂ) (P.eig 1 : ℂ)))) (adjoint2C P.Q)) := by
          simp only [cMatMul_assoc]
    _ = cMatMul P.Q (cMatMul id2C (adjoint2C P.Q)) := by
          rw [P.hQ.1, cMatMul_id2C_left]
          have hdiag : cMatMul (diag2C (1 / (P.eig 0 : ℂ)) (1 / (P.eig 1 : ℂ)))
              (diag2C (P.eig 0 : ℂ) (P.eig 1 : ℂ)) = id2C := by
            rw [mat2C_eq_iff]; unfold cMatMul diag2C id2C mat2C
            simp only [Fin.sum_univ_two, Fin.isValue]
            refine ⟨by field_simp [he0]; ring, by ring, by ring, by field_simp [he1]; ring⟩
          rw [hdiag]
    _ = id2C := by rw [cMatMul_id2C_left, P.hQ.2]

lemma PosDiag2C.invMat_frobSq_sandwich_le {a : ℝ} (ha : 0 < a) (P₁ P₂ : PosDiag2C a)
    (A : Fin 2 → Fin 2 → ℂ) :
    frobSq2C (cMatMul P₁.invMat (cMatMul A P₂.invMat)) ≤ (1 / a ^ 2) * frobSq2C A := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  let M : ℝ := 1 / Real.sqrt a
  have hM_nn : 0 ≤ M := by positivity
  have hb1 : ∀ i, |1 / P₁.eig i| ≤ M := fun i => by
    have hpos : 0 < P₁.eig i := lt_of_lt_of_le hsa (P₁.heig i)
    rw [abs_of_pos (one_div_pos.mpr hpos)]
    exact one_div_le_one_div_of_le hsa (P₁.heig i)
  have hb2 : ∀ j, |1 / P₂.eig j| ≤ M := fun j => by
    have hpos : 0 < P₂.eig j := lt_of_lt_of_le hsa (P₂.heig j)
    rw [abs_of_pos (one_div_pos.mpr hpos)]
    exact one_div_le_one_div_of_le hsa (P₂.heig j)
  let A' := cMatMul (adjoint2C P₁.Q) (cMatMul A P₂.Q)
  have hA' : frobSq2C A' = frobSq2C A := by
    unfold A'
    rw [frobSq2C_cMatMul_unitary_left _ _ (isUnitary2C_adjoint2C P₁.hQ),
      frobSq2C_cMatMul_unitary_right _ _ P₂.hQ]
  have hrew : cMatMul P₁.invMat (cMatMul A P₂.invMat) =
      cMatMul P₁.Q (cMatMul (cMatMul (diag2C ((1 / P₁.eig 0 : ℝ) : ℂ) ((1 / P₁.eig 1 : ℝ) : ℂ))
        (cMatMul A' (diag2C ((1 / P₂.eig 0 : ℝ) : ℂ) ((1 / P₂.eig 1 : ℝ) : ℂ))))
        (adjoint2C P₂.Q)) := by
    unfold PosDiag2C.invMat A'
    push_cast
    simp only [cMatMul_assoc]
  rw [hrew, frobSq2C_cMatMul_unitary_left _ _ P₁.hQ,
    frobSq2C_cMatMul_unitary_right _ _ (isUnitary2C_adjoint2C P₂.hQ)]
  have hbd := frobSq2C_diag_sandwich_le (1 / P₁.eig 0) (1 / P₁.eig 1)
    (1 / P₂.eig 0) (1 / P₂.eig 1) M M hM_nn hM_nn (hb1 0) (hb1 1) (hb2 0) (hb2 1) A'
  rw [hA'] at hbd
  have hMsq : (M * M) ^ 2 = 1 / a ^ 2 := by
    unfold M
    have hsqa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
    calc
      (1 / Real.sqrt a * (1 / Real.sqrt a)) ^ 2
          = (1 / (Real.sqrt a * Real.sqrt a)) ^ 2 := by ring
      _ = (1 / a) ^ 2 := by rw [hsqa]
      _ = 1 / a ^ 2 := by ring
  rwa [hMsq] at hbd

lemma PosDiag2C.invMat_op_left_le {a : ℝ} (ha : 0 < a) (P : PosDiag2C a) (A : Fin 2 → Fin 2 → ℂ) :
    frobSq2C (cMatMul P.invMat A) ≤ (1 / a) * frobSq2C A := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  let M : ℝ := 1 / Real.sqrt a
  have hM_nn : 0 ≤ M := by positivity
  have hb : ∀ i, |1 / P.eig i| ≤ M := fun i => by
    have hpos : 0 < P.eig i := lt_of_lt_of_le hsa (P.heig i)
    rw [abs_of_pos (one_div_pos.mpr hpos)]
    exact one_div_le_one_div_of_le hsa (P.heig i)
  let A' := cMatMul (adjoint2C P.Q) A
  have hA' : frobSq2C A' = frobSq2C A :=
    frobSq2C_cMatMul_unitary_left _ _ (isUnitary2C_adjoint2C P.hQ)
  have hrew : cMatMul P.invMat A =
      cMatMul P.Q (cMatMul (diag2C ((1 / P.eig 0 : ℝ) : ℂ) ((1 / P.eig 1 : ℝ) : ℂ))
        (cMatMul A' (diag2C (1 : ℝ) (1 : ℝ)))) := by
    unfold PosDiag2C.invMat A'
    have hid : diag2C ((1 : ℝ) : ℂ) ((1 : ℝ) : ℂ) = id2C := by
      rw [mat2C_eq_iff]; unfold diag2C id2C mat2C; simp only [Complex.ofReal_one, and_self]
    rw [hid, cMatMul_id2C_right]
    push_cast
    simp only [cMatMul_assoc]
  rw [hrew, frobSq2C_cMatMul_unitary_left _ _ P.hQ]
  have hbd := frobSq2C_diag_sandwich_le (1 / P.eig 0) (1 / P.eig 1) 1 1 M 1
    hM_nn zero_le_one (hb 0) (hb 1) (by norm_num) (by norm_num) A'
  rw [hA', mul_one] at hbd
  have hMsq : M ^ 2 = 1 / a := by
    unfold M; rw [div_pow, one_pow, Real.sq_sqrt ha.le]
  rwa [hMsq] at hbd

lemma PosDiag2C.invMat_op_right_le {a : ℝ} (ha : 0 < a) (A : Fin 2 → Fin 2 → ℂ) (P : PosDiag2C a) :
    frobSq2C (cMatMul A P.invMat) ≤ (1 / a) * frobSq2C A := by
  rw [← frobSq2C_adjoint2C, adjoint2C_cMatMul]
  have hadj : adjoint2C P.invMat = P.invMat := by
    unfold PosDiag2C.invMat
    rw [adjoint2C_cMatMul, adjoint2C_cMatMul, adjoint2C_adjoint2C]
    have hd : adjoint2C (diag2C (1 / (P.eig 0 : ℂ)) (1 / (P.eig 1 : ℂ))) =
        diag2C (1 / (P.eig 0 : ℂ)) (1 / (P.eig 1 : ℂ)) := by
      rw [mat2C_eq_iff]
      unfold adjoint2C diag2C mat2C
      simp only [map_div₀, map_one, Complex.conj_ofReal, map_zero, and_self]
    rw [hd, cMatMul_assoc]
  rw [hadj]
  have h := P.invMat_op_left_le ha (adjoint2C A)
  rwa [frobSq2C_adjoint2C] at h

lemma vecSq2C_mulVec2C_le (M : Fin 2 → Fin 2 → ℂ) (v : Fin 2 → ℂ) :
    vecSq2C (mulVec2C M v) ≤ frobSq2C M * vecSq2C v := by
  have hrow : ∀ i : Fin 2, Complex.normSq (M i 0 * v 0 + M i 1 * v 1) ≤
      (Complex.normSq (M i 0) + Complex.normSq (M i 1)) * vecSq2C v := by
    intro i
    have hnorm : ‖M i 0 * v 0 + M i 1 * v 1‖ ≤ ‖M i 0‖ * ‖v 0‖ + ‖M i 1‖ * ‖v 1‖ :=
      (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hcs : (‖M i 0‖ * ‖v 0‖ + ‖M i 1‖ * ‖v 1‖) ^ 2 ≤
        (‖M i 0‖ ^ 2 + ‖M i 1‖ ^ 2) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
      nlinarith [sq_nonneg (‖M i 0‖ * ‖v 1‖ - ‖M i 1‖ * ‖v 0‖)]
    rw [Complex.sq_norm] at hsq
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm] at hcs
    unfold vecSq2C
    exact hsq.trans hcs
  unfold vecSq2C mulVec2C frobSq2C
  have h0 := hrow 0
  have h1 := hrow 1
  unfold vecSq2C at h0 h1
  nlinarith

lemma PosDiag2C.vecSq2C_invMat_le {a : ℝ} (ha : 0 < a) (P : PosDiag2C a) (v : Fin 2 → ℂ) :
    vecSq2C (mulVec2C P.invMat v) ≤ (1 / a) * vecSq2C v := by
  have hmul : ∀ A B v, mulVec2C (cMatMul A B) v = mulVec2C A (mulVec2C B v) := by
    intro A B v; funext i; unfold mulVec2C cMatMul
    simp only [Fin.sum_univ_two, Fin.isValue]; ring
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  let D := diag2C (1 / (P.eig 0 : ℂ)) (1 / (P.eig 1 : ℂ))
  have hdiag : ∀ w : Fin 2 → ℂ, vecSq2C (mulVec2C D w) ≤ (1 / a) * vecSq2C w := by
    intro w
    have h0 : Complex.normSq (1 / (P.eig 0 : ℂ) * w 0 + 0 * w 1) ≤
        (1 / a) * Complex.normSq (w 0) := by
      rw [zero_mul, add_zero, Complex.normSq_mul, Complex.normSq_div, Complex.normSq_one,
        Complex.normSq_ofReal]
      have ha_le : a ≤ P.eig 0 * P.eig 0 := by
        have h := pow_le_pow_left₀ hsa.le (P.heig 0) 2
        rw [Real.sq_sqrt ha.le] at h
        linarith [sq (P.eig 0)]
      have hdiv : 1 / (P.eig 0 * P.eig 0) ≤ 1 / a := one_div_le_one_div_of_le ha ha_le
      exact mul_le_mul_of_nonneg_right hdiv (Complex.normSq_nonneg _)
    have h1 : Complex.normSq (0 * w 0 + 1 / (P.eig 1 : ℂ) * w 1) ≤
        (1 / a) * Complex.normSq (w 1) := by
      rw [zero_mul, zero_add, Complex.normSq_mul, Complex.normSq_div, Complex.normSq_one,
        Complex.normSq_ofReal]
      have ha_le : a ≤ P.eig 1 * P.eig 1 := by
        have h := pow_le_pow_left₀ hsa.le (P.heig 1) 2
        rw [Real.sq_sqrt ha.le] at h
        linarith [sq (P.eig 1)]
      have hdiv : 1 / (P.eig 1 * P.eig 1) ≤ 1 / a := one_div_le_one_div_of_le ha ha_le
      exact mul_le_mul_of_nonneg_right hdiv (Complex.normSq_nonneg _)
    unfold vecSq2C mulVec2C D diag2C mat2C
    linarith
  unfold PosDiag2C.invMat
  rw [hmul, vecSq2C_mulVec2C_unitary P.Q P.hQ, hmul]
  calc
    vecSq2C (mulVec2C D (mulVec2C (adjoint2C P.Q) v))
        ≤ (1 / a) * vecSq2C (mulVec2C (adjoint2C P.Q) v) := hdiag _
    _ = (1 / a) * vecSq2C v := by
        rw [vecSq2C_mulVec2C_unitary _ (isUnitary2C_adjoint2C P.hQ)]

lemma PosDiag2C.vecSq2C_conj_invMat_le {a : ℝ} (ha : 0 < a) (P : PosDiag2C a) (v : Fin 2 → ℂ) :
    vecSq2C (mulVec2C (conjMat2C P.invMat) v) ≤ (1 / a) * vecSq2C v := by
  let Pc : PosDiag2C a := ⟨conjMat2C P.Q, isUnitary2C_conjMat2C P.hQ, P.eig, P.heig⟩
  have heq : conjMat2C P.invMat = Pc.invMat := by
    rw [mat2C_eq_iff]
    unfold conjMat2C PosDiag2C.invMat Pc cMatMul diag2C adjoint2C mat2C
    simp only [Fin.sum_univ_two, Fin.isValue, map_add, map_mul, map_div₀, map_one,
      Complex.conj_ofReal, map_zero]
    refine ⟨rfl, rfl, rfl, rfl⟩
  rw [heq]
  exact Pc.vecSq2C_invMat_le ha v

lemma frobSq4_actLeg1_le (M : Fin 2 → Fin 2 → ℂ) (C : ℝ)
    (hM : ∀ v, vecSq2C (mulVec2C M v) ≤ C * vecSq2C v)
    (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) : frobSq4 (actLeg1 M T) ≤ C * frobSq4 T := by
  unfold frobSq4 actLeg1
  calc
    ∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
        Complex.normSq (∑ p : Fin 2, M i₁ p * T p i₂ j₁ j₂)
        = ∑ i₂ : Fin 2, ∑ j₁ : Fin 2, ∑ j₂ : Fin 2, ∑ i₁ : Fin 2,
            Complex.normSq (∑ p : Fin 2, M i₁ p * T p i₂ j₁ j₂) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun _ _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ ≤ ∑ i₂ : Fin 2, ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
            C * ∑ i₁ : Fin 2, Complex.normSq (T i₁ i₂ j₁ j₂) := by
          refine Finset.sum_le_sum (fun i₂ _ => Finset.sum_le_sum (fun j₁ _ =>
            Finset.sum_le_sum (fun j₂ _ => ?_)))
          have hv := hM (fun p => T p i₂ j₁ j₂)
          unfold vecSq2C mulVec2C at hv
          simpa only [Fin.sum_univ_two, Fin.isValue] using hv
    _ = C * ∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
            Complex.normSq (T i₁ i₂ j₁ j₂) := by
          simp only [← Finset.mul_sum]
          congr 1
          symm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun _ _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

lemma frobSq4_actLeg2_le (M : Fin 2 → Fin 2 → ℂ) (C : ℝ)
    (hM : ∀ v, vecSq2C (mulVec2C M v) ≤ C * vecSq2C v)
    (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) : frobSq4 (actLeg2 M T) ≤ C * frobSq4 T := by
  unfold frobSq4 actLeg2
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i₁ _ => ?_)
  calc
    ∑ i₂ : Fin 2, ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
        Complex.normSq (∑ p : Fin 2, M i₂ p * T i₁ p j₁ j₂)
        = ∑ j₁ : Fin 2, ∑ j₂ : Fin 2, ∑ i₂ : Fin 2,
            Complex.normSq (∑ p : Fin 2, M i₂ p * T i₁ p j₁ j₂) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ ≤ ∑ j₁ : Fin 2, ∑ j₂ : Fin 2, C * ∑ i₂ : Fin 2, Complex.normSq (T i₁ i₂ j₁ j₂) := by
          refine Finset.sum_le_sum (fun j₁ _ => Finset.sum_le_sum (fun j₂ _ => ?_))
          have hv := hM (fun p => T i₁ p j₁ j₂)
          unfold vecSq2C mulVec2C at hv
          simpa only [Fin.sum_univ_two, Fin.isValue] using hv
    _ = C * ∑ i₂ : Fin 2, ∑ j₁ : Fin 2, ∑ j₂ : Fin 2, Complex.normSq (T i₁ i₂ j₁ j₂) := by
          simp only [← Finset.mul_sum]
          congr 1
          symm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

lemma frobSq4_actLeg3Conj_le (M : Fin 2 → Fin 2 → ℂ) (C : ℝ)
    (hM : ∀ v, vecSq2C (mulVec2C (conjMat2C M) v) ≤ C * vecSq2C v)
    (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) : frobSq4 (actLeg3Conj M T) ≤ C * frobSq4 T := by
  unfold frobSq4 actLeg3Conj
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i₁ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i₂ _ => ?_)
  rw [Finset.sum_comm]
  calc
    ∑ j₂ : Fin 2, ∑ j₁ : Fin 2,
        Complex.normSq (∑ q : Fin 2, starRingEnd ℂ (M j₁ q) * T i₁ i₂ q j₂)
        ≤ ∑ j₂ : Fin 2, C * ∑ j₁ : Fin 2, Complex.normSq (T i₁ i₂ j₁ j₂) := by
          refine Finset.sum_le_sum (fun j₂ _ => ?_)
          have hv := hM (fun q => T i₁ i₂ q j₂)
          unfold vecSq2C mulVec2C conjMat2C at hv
          simpa only [Fin.sum_univ_two, Fin.isValue] using hv
    _ = C * ∑ j₁ : Fin 2, ∑ j₂ : Fin 2, Complex.normSq (T i₁ i₂ j₁ j₂) := by
          rw [← Finset.mul_sum, Finset.sum_comm]

lemma frobSq4_actLeg4Conj_le (M : Fin 2 → Fin 2 → ℂ) (C : ℝ)
    (hM : ∀ v, vecSq2C (mulVec2C (conjMat2C M) v) ≤ C * vecSq2C v)
    (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) : frobSq4 (actLeg4Conj M T) ≤ C * frobSq4 T := by
  unfold frobSq4 actLeg4Conj
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i₁ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i₂ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun j₁ _ => ?_)
  have hv := hM (fun q => T i₁ i₂ j₁ q)
  unfold vecSq2C mulVec2C conjMat2C at hv
  simpa only [Fin.sum_univ_two, Fin.isValue] using hv

/-- **Claim H8 (Sylvester Square-Root & Power Error Budget `D_X`)**:
1. If `S₁, S₂` are positive Hermitian with eigenvalues `≥ √a > 0` (`PosDiag2C a`) and
   `S₁² - S₂² = Δ` with `‖Δ‖_F ≤ e₀`, then `‖S₁ - S₂‖_F ≤ e₀ / (2 √a)` and
   `‖S₁⁻¹ - S₂⁻¹‖_F ≤ e₀ / (2 a √a)`.
2. For any finite stack of blocks `K_i` of order `p_i ∈ {2, 4}` with perturbation `≤ e_i`,
   the whitened list perturbation satisfies `‖X_hat - X‖_stack ≤ D_X`, so the whitened distance
   error is at most `D_X + D_Y`. -/
theorem h8_power_error_budget (a e₀ : ℝ) (ha : 0 < a) (he₀ : 0 ≤ e₀) :
    (∀ P₁ P₂ : PosDiag2C a,
      let S₁ := P₁.toMat
      let S₂ := P₂.toMat
      let Δ := fun i j => cMatMul S₁ S₁ i j - cMatMul S₂ S₂ i j
      frobNorm2C Δ ≤ e₀ →
      frobNorm2C (fun i j => S₁ i j - S₂ i j) ≤ e₀ / (2 * Real.sqrt a) ∧
      frobNorm2C (fun i j => P₁.invMat i j - P₂.invMat i j) ≤ e₀ / (2 * a * Real.sqrt a)) ∧
    (∀ {n m₂ m₄ : ℕ} (W W_hat : Fin n → PosDiag2C a)
      (K K_hat : WhitenedList n m₂ m₄) (e₂ : Fin m₂ → ℝ) (e₄ : Fin m₄ → ℝ),
      (∀ f, frobNorm2C (fun i j => (W_hat f).invMat i j - (W f).invMat i j) ≤
        e₀ / (2 * a * Real.sqrt a)) →
      (∀ k, (K_hat.b2 k).fPos = (K.b2 k).fPos ∧ (K_hat.b2 k).fNeg = (K.b2 k).fNeg ∧
        frobNorm2C (fun i j => (K_hat.b2 k).val i j - (K.b2 k).val i j) ≤ e₂ k) →
      (∀ k, (K_hat.b4 k).f₁ = (K.b4 k).f₁ ∧ (K_hat.b4 k).f₂ = (K.b4 k).f₂ ∧
        (K_hat.b4 k).g₁ = (K.b4 k).g₁ ∧ (K_hat.b4 k).g₂ = (K.b4 k).g₂ ∧
        Real.sqrt (frobSq4 (fun i₁ i₂ j₁ j₂ =>
          (K_hat.b4 k).val i₁ i₂ j₁ j₂ - (K.b4 k).val i₁ i₂ j₁ j₂)) ≤ e₄ k) →
      let whiten (W' : Fin n → PosDiag2C a) (L : WhitenedList n m₂ m₄) : WhitenedList n m₂ m₄ :=
        { b2 := fun k => ⟨(L.b2 k).fPos, (L.b2 k).fNeg,
            cMatMul (W' (L.b2 k).fPos).invMat
              (cMatMul (L.b2 k).val (conjMat2C (W' (L.b2 k).fNeg).invMat))⟩
          b4 := fun k => ⟨(L.b4 k).f₁, (L.b4 k).f₂, (L.b4 k).g₁, (L.b4 k).g₂,
            actBlock4 (W' (L.b4 k).f₁).invMat (W' (L.b4 k).f₂).invMat
              (W' (L.b4 k).g₁).invMat (W' (L.b4 k).g₂).invMat (L.b4 k).val⟩ }
      let D_X := Real.sqrt
        ((∑ k : Fin m₂, a ^ (-2 : ℝ) *
            (e₂ k + (2 * e₀ / (2 * a)) * frobNorm2C (K.b2 k).val) ^ 2) +
          (∑ k : Fin m₄, a ^ (-4 : ℝ) *
            (e₄ k + (4 * e₀ / (2 * a)) * Real.sqrt (frobSq4 (K.b4 k).val)) ^ 2))
      stackNorm (subList (whiten W_hat K_hat) (whiten W K)) ≤ D_X) := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  refine ⟨?_, ?_⟩
  · intro P₁ P₂ S₁ S₂ Δ hΔ
    let V : Fin 2 → Fin 2 → ℂ := fun i j => S₁ i j - S₂ i j
    have hsylv : ∀ i j, cMatMul S₁ V i j + cMatMul V S₂ i j = Δ i j := by
      intro i j
      dsimp only [V, Δ]
      unfold cMatMul
      simp only [Fin.sum_univ_two, Fin.isValue]; ring
    let W : Fin 2 → Fin 2 → ℂ := cMatMul (adjoint2C P₁.Q) (cMatMul V P₂.Q)
    let D : Fin 2 → Fin 2 → ℂ := cMatMul (adjoint2C P₁.Q) (cMatMul Δ P₂.Q)
    have hdiag_sylv : ∀ i j : Fin 2,
        ((P₁.eig i + P₂.eig j : ℝ) : ℂ) * W i j = D i j := by
      intro i j
      let E₁ := diag2C (P₁.eig 0 : ℂ) (P₁.eig 1 : ℂ)
      let E₂ := diag2C (P₂.eig 0 : ℂ) (P₂.eig 1 : ℂ)
      have hS1_l : cMatMul (adjoint2C P₁.Q) S₁ = cMatMul E₁ (adjoint2C P₁.Q) := by
        unfold S₁ PosDiag2C.toMat E₁
        rw [← cMatMul_assoc, P₁.hQ.1, cMatMul_id2C_left]
      have hS2_r : cMatMul S₂ P₂.Q = cMatMul P₂.Q E₂ := by
        unfold S₂ PosDiag2C.toMat E₂
        rw [cMatMul_assoc, cMatMul_assoc, P₂.hQ.1, cMatMul_id2C_right]
      have hlhs : cMatMul E₁ W i j + cMatMul W E₂ i j = D i j := by
        have h1 : cMatMul E₁ W = cMatMul (adjoint2C P₁.Q) (cMatMul (cMatMul S₁ V) P₂.Q) := by
          unfold W; rw [← cMatMul_assoc, ← hS1_l, cMatMul_assoc, cMatMul_assoc]
        have h2 : cMatMul W E₂ = cMatMul (adjoint2C P₁.Q) (cMatMul (cMatMul V S₂) P₂.Q) := by
          unfold W; rw [cMatMul_assoc, cMatMul_assoc, ← hS2_r, ← cMatMul_assoc V S₂ P₂.Q]
        rw [h1, h2]
        dsimp only [D]
        have hadd : ∀ (X Y Z₁ Z₂ : Fin 2 → Fin 2 → ℂ),
            cMatMul X (cMatMul Z₁ Y) i j + cMatMul X (cMatMul Z₂ Y) i j =
              cMatMul X (cMatMul (fun a b => Z₁ a b + Z₂ a b) Y) i j := by
          intro X Y Z₁ Z₂; unfold cMatMul; simp only [Fin.sum_univ_two, Fin.isValue]; ring
        rw [hadd]
        have hSV : (fun a b => cMatMul S₁ V a b + cMatMul V S₂ a b) = Δ := by
          funext a b; exact hsylv a b
        rw [hSV]
      have hE : cMatMul E₁ W i j + cMatMul W E₂ i j =
          ((P₁.eig i + P₂.eig j : ℝ) : ℂ) * W i j := by
        unfold cMatMul E₁ E₂ diag2C mat2C
        rcases fin2_eq_zero_or_one i with rfl | rfl <;>
          rcases fin2_eq_zero_or_one j with rfl | rfl <;>
          (simp only [Fin.sum_univ_two, Fin.isValue]; push_cast; ring)
      rw [← hE]; exact hlhs
    have hW_le : frobSq2C W ≤ frobSq2C D / (4 * a) := by
      have hentry : ∀ i j : Fin 2,
          (4 * a) * Complex.normSq (W i j) ≤ Complex.normSq (D i j) := by
        intro i j
        rw [← hdiag_sylv i j, Complex.normSq_mul, Complex.normSq_ofReal]
        have hge : 2 * Real.sqrt a ≤ P₁.eig i + P₂.eig j := by
          linarith [P₁.heig i, P₂.heig j]
        have hsq : 4 * a ≤ (P₁.eig i + P₂.eig j) * (P₁.eig i + P₂.eig j) := by
          have h1 : (2 * Real.sqrt a) ^ 2 ≤ (P₁.eig i + P₂.eig j) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hge 2
          have h2 : (2 * Real.sqrt a) ^ 2 = 4 * a := by
            rw [mul_pow, Real.sq_sqrt ha.le]; ring
          linarith [sq (P₁.eig i + P₂.eig j)]
        exact mul_le_mul_of_nonneg_right hsq (Complex.normSq_nonneg _)
      have hsum : (4 * a) * frobSq2C W ≤ frobSq2C D := by
        unfold frobSq2C
        linarith [hentry 0 0, hentry 0 1, hentry 1 0, hentry 1 1]
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hV_sq : frobSq2C V ≤ frobSq2C Δ / (4 * a) := by
      have hW_eq : frobSq2C W = frobSq2C V := by
        unfold W
        rw [frobSq2C_cMatMul_unitary_left _ _ (isUnitary2C_adjoint2C P₁.hQ),
          frobSq2C_cMatMul_unitary_right _ _ P₂.hQ]
      have hD_eq : frobSq2C D = frobSq2C Δ := by
        unfold D
        rw [frobSq2C_cMatMul_unitary_left _ _ (isUnitary2C_adjoint2C P₁.hQ),
          frobSq2C_cMatMul_unitary_right _ _ P₂.hQ]
      rwa [← hW_eq, ← hD_eq]
    have hV_norm : frobNorm2C V ≤ e₀ / (2 * Real.sqrt a) := by
      have h1 : frobNorm2C V ≤ frobNorm2C Δ / (2 * Real.sqrt a) := by
        unfold frobNorm2C
        have h4a : (4 * a : ℝ) = (2 * Real.sqrt a) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt ha.le]; ring
        have hsqrt := Real.sqrt_le_sqrt hV_sq
        rw [Real.sqrt_div (frobSq2C_nonneg _), h4a, Real.sqrt_sq (by positivity)] at hsqrt
        exact hsqrt
      exact h1.trans (div_le_div_of_nonneg_right hΔ (by positivity))
    have hinv_diff : (fun i j => P₁.invMat i j - P₂.invMat i j) =
        cMatMul P₁.invMat (cMatMul (fun i j => S₂ i j - S₁ i j) P₂.invMat) := by
      have hsub : cMatMul P₁.invMat (cMatMul (fun i j => S₂ i j - S₁ i j) P₂.invMat) =
          fun i j => cMatMul P₁.invMat (cMatMul S₂ P₂.invMat) i j -
            cMatMul P₁.invMat (cMatMul S₁ P₂.invMat) i j := by
        funext i j; unfold cMatMul; simp only [Fin.sum_univ_two, Fin.isValue]; ring
      rw [hsub]
      have ha1 : cMatMul P₁.invMat (cMatMul S₂ P₂.invMat) = P₁.invMat := by
        change cMatMul P₁.invMat (cMatMul P₂.toMat P₂.invMat) = P₁.invMat
        rw [P₂.mul_invMat ha, cMatMul_id2C_right]
      have ha2 : cMatMul P₁.invMat (cMatMul S₁ P₂.invMat) = P₂.invMat := by
        change cMatMul P₁.invMat (cMatMul P₁.toMat P₂.invMat) = P₂.invMat
        rw [← cMatMul_assoc, P₁.invMat_mul ha, cMatMul_id2C_left]
      rw [ha1, ha2]
    have hinv_sq : frobSq2C (fun i j => P₁.invMat i j - P₂.invMat i j) ≤
        (1 / a ^ 2) * frobSq2C V := by
      rw [hinv_diff]
      have hneg : frobSq2C (fun i j => S₂ i j - S₁ i j) = frobSq2C V := by
        unfold frobSq2C V
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
        ring
      exact (PosDiag2C.invMat_frobSq_sandwich_le ha P₁ P₂ _).trans (by rw [hneg])
    have hinv_norm : frobNorm2C (fun i j => P₁.invMat i j - P₂.invMat i j) ≤
        e₀ / (2 * a * Real.sqrt a) := by
      unfold frobNorm2C
      have h1 : Real.sqrt (frobSq2C (fun i j => P₁.invMat i j - P₂.invMat i j)) ≤
          Real.sqrt ((1 / a ^ 2) * frobSq2C V) := Real.sqrt_le_sqrt hinv_sq
      rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num), Real.sqrt_one,
        Real.sqrt_sq ha.le] at h1
      have h2 : (1 / a) * frobNorm2C V ≤ (1 / a) * (e₀ / (2 * Real.sqrt a)) :=
        mul_le_mul_of_nonneg_left hV_norm (by positivity)
      have heq : (1 / a) * (e₀ / (2 * Real.sqrt a)) = e₀ / (2 * a * Real.sqrt a) := by
        field_simp [ha.ne', hsa.ne']
      unfold frobNorm2C at h2
      linarith
    exact ⟨hV_norm, hinv_norm⟩
  -- Part 2: Stacked tensor error budget D_X
  · intro n m₂ m₄ W W_hat K K_hat e₂ e₄ hW_err hb2_spec hb4_spec whiten D_X
    let epsW : ℝ := e₀ / (2 * a * Real.sqrt a)
    have hepsW_nn : 0 ≤ epsW := by unfold epsW; positivity
    have hsqrt_inv : (1 / a) * epsW = e₀ / (2 * a ^ 2 * Real.sqrt a) := by
      unfold epsW; field_simp [ha.ne', hsa.ne']
    have hsqrt_a2 : Real.sqrt (a ^ (-2 : ℝ)) = 1 / a := by
      have hneg : a ^ (-2 : ℝ) = (a ^ 2)⁻¹ := by
        rw [(by norm_num : (-2 : ℝ) = -((2 : ℕ) : ℝ)), Real.rpow_neg ha.le, Real.rpow_natCast]
      rw [hneg, ← one_div, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq ha.le]
    have hsqrt_a4 : Real.sqrt (a ^ (-4 : ℝ)) = 1 / a ^ 2 := by
      have hneg : a ^ (-4 : ℝ) = (a ^ 4)⁻¹ := by
        rw [(by norm_num : (-4 : ℝ) = -((4 : ℕ) : ℝ)), Real.rpow_neg ha.le, Real.rpow_natCast]
      have ha4 : a ^ 4 = (a ^ 2) ^ 2 := by ring
      rw [hneg, ha4, ← one_div, Real.sqrt_div zero_le_one, Real.sqrt_one,
        Real.sqrt_sq (sq_nonneg a)]
    have hb2_err : ∀ k : Fin m₂,
        frobSq2C (fun i j => ((whiten W_hat K_hat).b2 k).val i j -
          ((whiten W K).b2 k).val i j) ≤
          a ^ (-2 : ℝ) * (e₂ k + (2 * e₀ / (2 * a)) * frobNorm2C (K.b2 k).val) ^ 2 := by
      intro k
      obtain ⟨hp1, hp2, hk2⟩ := hb2_spec k
      let f₁ := (K.b2 k).fPos
      let f₂ := (K.b2 k).fNeg
      let A := (W f₁).invMat
      let A' := (W_hat f₁).invMat
      let B := conjMat2C (W f₂).invMat
      let B' := conjMat2C (W_hat f₂).invMat
      let ΔA : Fin 2 → Fin 2 → ℂ := fun i j => A' i j - A i j
      let ΔB : Fin 2 → Fin 2 → ℂ := fun i j => B' i j - B i j
      let ΔK : Fin 2 → Fin 2 → ℂ := fun i j => (K_hat.b2 k).val i j - (K.b2 k).val i j
      have hsplit : (fun i j => ((whiten W_hat K_hat).b2 k).val i j -
          ((whiten W K).b2 k).val i j) =
          fun i j => (cMatMul A' (cMatMul ΔK B') i j + cMatMul ΔA (cMatMul (K.b2 k).val B') i j) +
            cMatMul A (cMatMul (K.b2 k).val ΔB) i j := by
        funext i j
        unfold whiten
        dsimp only
        rw [hp1, hp2]
        change cMatMul A' (cMatMul (K_hat.b2 k).val B') i j -
          cMatMul A (cMatMul (K.b2 k).val B) i j = _
        unfold cMatMul ΔA ΔB ΔK
        simp only [Fin.sum_univ_two, Fin.isValue]; ring
      have hnorm1 : frobNorm2C (cMatMul A' (cMatMul ΔK B')) ≤ (1 / a) * e₂ k := by
        have hsq : frobSq2C (cMatMul A' (cMatMul ΔK B')) ≤ (1 / a) * ((1 / a) * frobSq2C ΔK) := by
          refine ((W_hat f₁).invMat_op_left_le ha _).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          let Pc := PosDiag2C.mk (conjMat2C (W_hat f₂).Q)
            (isUnitary2C_conjMat2C (W_hat f₂).hQ) (W_hat f₂).eig (W_hat f₂).heig
          have hBc : B' = Pc.invMat := by
            rw [mat2C_eq_iff]; unfold B' conjMat2C PosDiag2C.invMat Pc cMatMul diag2C adjoint2C
              mat2C
            simp only [Fin.sum_univ_two, Fin.isValue, map_add, map_mul, map_div₀, map_one,
              Complex.conj_ofReal, map_zero]
            exact ⟨rfl, rfl, rfl, rfl⟩
          rw [hBc]
          exact Pc.invMat_op_right_le ha ΔK
        have hrt := Real.sqrt_le_sqrt hsq
        have h1a : (1 / a) * ((1 / a) * frobSq2C ΔK) = (1 / a) ^ 2 * frobSq2C ΔK := by ring
        rw [h1a, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hrt
        exact hrt.trans (mul_le_mul_of_nonneg_left hk2 (by positivity))
      have hnorm2 : frobNorm2C (cMatMul ΔA (cMatMul (K.b2 k).val B')) ≤
          epsW * (1 / Real.sqrt a) * frobNorm2C (K.b2 k).val := by
        have hsq1 : frobSq2C (cMatMul ΔA (cMatMul (K.b2 k).val B')) ≤
            frobSq2C ΔA * ((1 / a) * frobSq2C (K.b2 k).val) := by
          refine (frobSq2C_cMatMul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (frobSq2C_nonneg _))
          let Pc := PosDiag2C.mk (conjMat2C (W_hat f₂).Q)
            (isUnitary2C_conjMat2C (W_hat f₂).hQ) (W_hat f₂).eig (W_hat f₂).heig
          have hBc : B' = Pc.invMat := by
            rw [mat2C_eq_iff]; unfold B' conjMat2C PosDiag2C.invMat Pc cMatMul diag2C adjoint2C
              mat2C
            simp only [Fin.sum_univ_two, Fin.isValue, map_add, map_mul, map_div₀, map_one,
              Complex.conj_ofReal, map_zero]
            exact ⟨rfl, rfl, rfl, rfl⟩
          rw [hBc]
          exact Pc.invMat_op_right_le ha (K.b2 k).val
        have hrt := Real.sqrt_le_sqrt hsq1
        have h1a : 1 / a = (1 / Real.sqrt a) ^ 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt ha.le]
        rw [h1a, Real.sqrt_mul (frobSq2C_nonneg _), Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (by positivity)] at hrt
        have hΔA : frobNorm2C ΔA ≤ epsW := hW_err f₁
        calc
          frobNorm2C (cMatMul ΔA (cMatMul (K.b2 k).val B'))
              ≤ frobNorm2C ΔA * ((1 / Real.sqrt a) * frobNorm2C (K.b2 k).val) := hrt
          _ ≤ epsW * ((1 / Real.sqrt a) * frobNorm2C (K.b2 k).val) :=
              mul_le_mul_of_nonneg_right hΔA (mul_nonneg (by positivity) (frobNorm2C_nonneg _))
          _ = epsW * (1 / Real.sqrt a) * frobNorm2C (K.b2 k).val := by ring
      have hnorm3 : frobNorm2C (cMatMul A (cMatMul (K.b2 k).val ΔB)) ≤
          (1 / Real.sqrt a) * epsW * frobNorm2C (K.b2 k).val := by
        have hsq1 : frobSq2C (cMatMul A (cMatMul (K.b2 k).val ΔB)) ≤
            (1 / a) * (frobSq2C (K.b2 k).val * frobSq2C ΔB) := by
          refine ((W f₁).invMat_op_left_le ha _).trans ?_
          exact mul_le_mul_of_nonneg_left (frobSq2C_cMatMul_le _ _) (by positivity)
        have hrt := Real.sqrt_le_sqrt hsq1
        have h1a : 1 / a = (1 / Real.sqrt a) ^ 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt ha.le]
        rw [h1a, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
          Real.sqrt_mul (frobSq2C_nonneg _)] at hrt
        have hΔB : frobNorm2C ΔB ≤ epsW := by
          have hconj_eq : frobSq2C ΔB =
              frobSq2C (fun i j => (W_hat f₂).invMat i j - (W f₂).invMat i j) := by
            unfold ΔB B' B conjMat2C frobSq2C
            simp only [← map_sub, Complex.normSq_conj]
          unfold frobNorm2C at *; rw [hconj_eq]; exact hW_err f₂
        calc
          frobNorm2C (cMatMul A (cMatMul (K.b2 k).val ΔB))
              ≤ (1 / Real.sqrt a) * (frobNorm2C (K.b2 k).val * frobNorm2C ΔB) := hrt
          _ ≤ (1 / Real.sqrt a) * (frobNorm2C (K.b2 k).val * epsW) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hΔB (frobNorm2C_nonneg _)) (by positivity)
          _ = (1 / Real.sqrt a) * epsW * frobNorm2C (K.b2 k).val := by ring
      have htot_norm : frobNorm2C (fun i j => ((whiten W_hat K_hat).b2 k).val i j -
          ((whiten W K).b2 k).val i j) ≤
          (1 / a) * (e₂ k + (2 * e₀ / (2 * a)) * frobNorm2C (K.b2 k).val) := by
        rw [hsplit]
        have htri1 := frobNorm2C_add_le
          (fun i j => cMatMul A' (cMatMul ΔK B') i j +
            cMatMul ΔA (cMatMul (K.b2 k).val B') i j)
          (cMatMul A (cMatMul (K.b2 k).val ΔB))
        have htri2 := frobNorm2C_add_le
          (cMatMul A' (cMatMul ΔK B')) (cMatMul ΔA (cMatMul (K.b2 k).val B'))
        have heps_mul : epsW * (1 / Real.sqrt a) = e₀ / (2 * a ^ 2) := by
          unfold epsW
          calc
            e₀ / (2 * a * Real.sqrt a) * (1 / Real.sqrt a)
                = e₀ / (2 * a * (Real.sqrt a * Real.sqrt a)) := by ring
            _ = e₀ / (2 * a * a) := by rw [Real.mul_self_sqrt ha.le]
            _ = e₀ / (2 * a ^ 2) := by ring
        have hcomb : (1 / a) * e₂ k + epsW * (1 / Real.sqrt a) * frobNorm2C (K.b2 k).val +
            (1 / Real.sqrt a) * epsW * frobNorm2C (K.b2 k).val =
            (1 / a) * (e₂ k + (2 * e₀ / (2 * a)) * frobNorm2C (K.b2 k).val) := by
          rw [mul_comm (1 / Real.sqrt a) epsW, heps_mul]
          ring
        linarith
      have hnn_rhs : 0 ≤ (1 / a) * (e₂ k + (2 * e₀ / (2 * a)) * frobNorm2C (K.b2 k).val) := by
        have he2_nn : 0 ≤ e₂ k := (frobNorm2C_nonneg _).trans hk2
        exact mul_nonneg (by positivity)
          (add_nonneg he2_nn (mul_nonneg (by positivity) (frobNorm2C_nonneg _)))
      have hsq := pow_le_pow_left₀ (frobNorm2C_nonneg _) htot_norm 2
      unfold frobNorm2C at hsq
      rw [Real.sq_sqrt (frobSq2C_nonneg _), mul_pow] at hsq
      have hpow2 : (1 / a) ^ 2 = a ^ (-2 : ℝ) := by
        rw [(by norm_num : (-2 : ℝ) = -((2 : ℕ) : ℝ)), Real.rpow_neg ha.le, Real.rpow_natCast,
          one_div, inv_pow]
      rwa [hpow2] at hsq
    have hb4_err : ∀ k : Fin m₄,
        frobSq4 (fun i₁ i₂ j₁ j₂ => ((whiten W_hat K_hat).b4 k).val i₁ i₂ j₁ j₂ -
          ((whiten W K).b4 k).val i₁ i₂ j₁ j₂) ≤
          a ^ (-4 : ℝ) *
            (e₄ k + (4 * e₀ / (2 * a)) * Real.sqrt (frobSq4 (K.b4 k).val)) ^ 2 := by
      intro k
      obtain ⟨hp1, hp2, hp3, hp4, hk4⟩ := hb4_spec k
      let f₁ := (K.b4 k).f₁
      let f₂ := (K.b4 k).f₂
      let g₁ := (K.b4 k).g₁
      let g₂ := (K.b4 k).g₂
      let A₁ := (W f₁).invMat
      let A₁' := (W_hat f₁).invMat
      let A₂ := (W f₂).invMat
      let A₂' := (W_hat f₂).invMat
      let B₁ := (W g₁).invMat
      let B₁' := (W_hat g₁).invMat
      let B₂ := (W g₂).invMat
      let B₂' := (W_hat g₂).invMat
      let T₀ := (K.b4 k).val
      let T₁ := (K_hat.b4 k).val
      let dT : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ :=
        fun i₁ i₂ j₁ j₂ => T₁ i₁ i₂ j₁ j₂ - T₀ i₁ i₂ j₁ j₂
      let dA₁ : Fin 2 → Fin 2 → ℂ := fun i j => A₁' i j - A₁ i j
      let dA₂ : Fin 2 → Fin 2 → ℂ := fun i j => A₂' i j - A₂ i j
      let dB₁ : Fin 2 → Fin 2 → ℂ := fun i j => B₁' i j - B₁ i j
      let dB₂ : Fin 2 → Fin 2 → ℂ := fun i j => B₂' i j - B₂ i j
      let E₀ := actBlock4 A₁' A₂' B₁' B₂' dT
      let E₁ := actLeg1 dA₁ (actLeg2 A₂' (actLeg3Conj B₁' (actLeg4Conj B₂' T₀)))
      let E₂ := actLeg1 A₁ (actLeg2 dA₂ (actLeg3Conj B₁' (actLeg4Conj B₂' T₀)))
      let E₃ := actLeg1 A₁ (actLeg2 A₂ (actLeg3Conj dB₁ (actLeg4Conj B₂' T₀)))
      let E₄ := actLeg1 A₁ (actLeg2 A₂ (actLeg3Conj B₁ (actLeg4Conj dB₂ T₀)))
      have hsplit4 : ∀ i₁ i₂ j₁ j₂, ((whiten W_hat K_hat).b4 k).val i₁ i₂ j₁ j₂ -
          ((whiten W K).b4 k).val i₁ i₂ j₁ j₂ =
          E₀ i₁ i₂ j₁ j₂ + E₁ i₁ i₂ j₁ j₂ + E₂ i₁ i₂ j₁ j₂ +
            E₃ i₁ i₂ j₁ j₂ + E₄ i₁ i₂ j₁ j₂ := by
        intro i₁ i₂ j₁ j₂
        unfold whiten E₀ E₁ E₂ E₃ E₄
        dsimp only
        rw [hp1, hp2, hp3, hp4]
        change actBlock4 A₁' A₂' B₁' B₂' T₁ i₁ i₂ j₁ j₂ -
          actBlock4 A₁ A₂ B₁ B₂ T₀ i₁ i₂ j₁ j₂ = _
        unfold actBlock4 actLeg1 actLeg2 actLeg3Conj actLeg4Conj dT dA₁ dA₂ dB₁ dB₂
        simp only [Fin.sum_univ_two, Fin.isValue, map_sub]
        ring
      have hmink4 : ∀ (P Q : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ),
          Real.sqrt (frobSq4 (fun i₁ i₂ j₁ j₂ => P i₁ i₂ j₁ j₂ + Q i₁ i₂ j₁ j₂)) ≤
            Real.sqrt (frobSq4 P) + Real.sqrt (frobSq4 Q) := by
        intro P Q
        let toF : (Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) →
            (Fin 2 × Fin 2 × Fin 2 × Fin 2 → ℂ) := fun X p => X p.1 p.2.1 p.2.2.1 p.2.2.2
        have hf : ∀ X, frobSq4 X = ∑ p : Fin 2 × Fin 2 × Fin 2 × Fin 2,
            Complex.normSq (toF X p) := fun X => by
          unfold frobSq4 toF; simp only [Fintype.sum_prod_type]
        rw [hf, hf P, hf Q]
        let e := (Fintype.equivFin (Fin 2 × Fin 2 × Fin 2 × Fin 2)).symm
        have heq : ∀ f : Fin 2 × Fin 2 × Fin 2 × Fin 2 → ℂ,
            ∑ p, Complex.normSq (f p) = ∑ t : Fin 16, Complex.normSq (f (e t)) :=
          fun f => (Fintype.sum_equiv e (fun t => Complex.normSq (f (e t)))
            (fun p => Complex.normSq (f p)) (fun _ => rfl)).symm
        rw [heq (toF (fun i₁ i₂ j₁ j₂ => P i₁ i₂ j₁ j₂ + Q i₁ i₂ j₁ j₂)),
          heq (toF P), heq (toF Q)]
        exact minkowski_fin_complex (fun t => toF P (e t)) (fun t => toF Q (e t))
      have hop : ∀ (P : PosDiag2C a) v, vecSq2C (mulVec2C P.invMat v) ≤ (1 / a) * vecSq2C v :=
        fun P v => P.vecSq2C_invMat_le ha v
      have hopc : ∀ (P : PosDiag2C a) v,
          vecSq2C (mulVec2C (conjMat2C P.invMat) v) ≤ (1 / a) * vecSq2C v :=
        fun P v => P.vecSq2C_conj_invMat_le ha v
      have hE₀_bd : Real.sqrt (frobSq4 E₀) ≤ (1 / a ^ 2) * e₄ k := by
        have hsq : frobSq4 E₀ ≤ (1 / a) ^ 4 * frobSq4 dT := by
          unfold E₀ actBlock4
          calc
            frobSq4 (actLeg1 A₁' (actLeg2 A₂' (actLeg3Conj B₁' (actLeg4Conj B₂' dT))))
                ≤ (1 / a) * frobSq4 (actLeg2 A₂' (actLeg3Conj B₁' (actLeg4Conj B₂' dT))) :=
                  frobSq4_actLeg1_le _ _ (hop (W_hat f₁)) _
            _ ≤ (1 / a) * ((1 / a) * frobSq4 (actLeg3Conj B₁' (actLeg4Conj B₂' dT))) :=
                  mul_le_mul_of_nonneg_left (frobSq4_actLeg2_le _ _ (hop (W_hat f₂)) _)
                    (by positivity)
            _ ≤ (1 / a) * ((1 / a) * ((1 / a) * frobSq4 (actLeg4Conj B₂' dT))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                    (frobSq4_actLeg3Conj_le _ _ (hopc (W_hat g₁)) _) (by positivity))
                    (by positivity)
            _ ≤ (1 / a) * ((1 / a) * ((1 / a) * ((1 / a) * frobSq4 dT))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (frobSq4_actLeg4Conj_le _ _ (hopc (W_hat g₂)) _)
                      (by positivity)) (by positivity)) (by positivity)
            _ = (1 / a) ^ 4 * frobSq4 dT := by ring
        have h1a2 : (1 / a) ^ 4 = (1 / a ^ 2) ^ 2 := by ring
        rw [h1a2] at hsq
        have hrt := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hrt
        exact hrt.trans (mul_le_mul_of_nonneg_left hk4 (by positivity))
      have hdA_bd : ∀ f v,
          vecSq2C (mulVec2C (fun i j => (W_hat f).invMat i j - (W f).invMat i j) v) ≤
          epsW ^ 2 * vecSq2C v := by
        intro f v
        refine (vecSq2C_mulVec2C_le _ v).trans (mul_le_mul_of_nonneg_right ?_ (vecSq2C_nonneg _))
        have hn := hW_err f
        have hsq := pow_le_pow_left₀ (frobNorm2C_nonneg _) hn 2
        unfold frobNorm2C at hsq
        rwa [Real.sq_sqrt (frobSq2C_nonneg _)] at hsq
      have hdB_bd : ∀ f v, vecSq2C (mulVec2C (conjMat2C
          (fun i j => (W_hat f).invMat i j - (W f).invMat i j)) v) ≤ epsW ^ 2 * vecSq2C v := by
        intro f v
        refine (vecSq2C_mulVec2C_le _ v).trans (mul_le_mul_of_nonneg_right ?_ (vecSq2C_nonneg _))
        rw [frobSq2C_conjMat2C]
        have hn := hW_err f
        have hsq := pow_le_pow_left₀ (frobNorm2C_nonneg _) hn 2
        unfold frobNorm2C at hsq
        rwa [Real.sq_sqrt (frobSq2C_nonneg _)] at hsq
      have hE_diff_bd : ∀ (X₁ : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ),
          frobSq4 X₁ ≤ epsW ^ 2 * (1 / a) ^ 3 * frobSq4 T₀ →
          Real.sqrt (frobSq4 X₁) ≤ (1 / a ^ 2) * (e₀ / (2 * a)) * Real.sqrt (frobSq4 T₀) := by
        intro X₁ hX₁
        have hcoef : epsW ^ 2 * (1 / a) ^ 3 = ((1 / a ^ 2) * (e₀ / (2 * a))) ^ 2 := by
          unfold epsW
          have hsqa : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
          calc
            (e₀ / (2 * a * Real.sqrt a)) ^ 2 * (1 / a) ^ 3
                = e₀ ^ 2 / (4 * a ^ 2 * (Real.sqrt a) ^ 2 * a ^ 3) := by ring
            _ = e₀ ^ 2 / (4 * a ^ 2 * a * a ^ 3) := by rw [hsqa]
            _ = ((1 / a ^ 2) * (e₀ / (2 * a))) ^ 2 := by ring
        rw [hcoef] at hX₁
        have hrt := Real.sqrt_le_sqrt hX₁
        rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hrt
      have hE₁_bd : Real.sqrt (frobSq4 E₁) ≤
          (1 / a ^ 2) * (e₀ / (2 * a)) * Real.sqrt (frobSq4 T₀) := by
        apply hE_diff_bd
        unfold E₁
        calc
          frobSq4 (actLeg1 dA₁ (actLeg2 A₂' (actLeg3Conj B₁' (actLeg4Conj B₂' T₀))))
              ≤ epsW ^ 2 * frobSq4 (actLeg2 A₂' (actLeg3Conj B₁' (actLeg4Conj B₂' T₀))) :=
                frobSq4_actLeg1_le _ _ (hdA_bd f₁) _
          _ ≤ epsW ^ 2 * ((1 / a) * frobSq4 (actLeg3Conj B₁' (actLeg4Conj B₂' T₀))) :=
                mul_le_mul_of_nonneg_left (frobSq4_actLeg2_le _ _ (hop (W_hat f₂)) _) (sq_nonneg _)
          _ ≤ epsW ^ 2 * ((1 / a) * ((1 / a) * frobSq4 (actLeg4Conj B₂' T₀))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (frobSq4_actLeg3Conj_le _ _ (hopc (W_hat g₁)) _) (by positivity)) (sq_nonneg _)
          _ ≤ epsW ^ 2 * ((1 / a) * ((1 / a) * ((1 / a) * frobSq4 T₀))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (frobSq4_actLeg4Conj_le _ _ (hopc (W_hat g₂)) _)
                    (by positivity)) (by positivity)) (sq_nonneg _)
          _ = epsW ^ 2 * (1 / a) ^ 3 * frobSq4 T₀ := by ring
      have hE₂_bd : Real.sqrt (frobSq4 E₂) ≤
          (1 / a ^ 2) * (e₀ / (2 * a)) * Real.sqrt (frobSq4 T₀) := by
        apply hE_diff_bd
        unfold E₂
        calc
          frobSq4 (actLeg1 A₁ (actLeg2 dA₂ (actLeg3Conj B₁' (actLeg4Conj B₂' T₀))))
              ≤ (1 / a) * frobSq4 (actLeg2 dA₂ (actLeg3Conj B₁' (actLeg4Conj B₂' T₀))) :=
                frobSq4_actLeg1_le _ _ (hop (W f₁)) _
          _ ≤ (1 / a) * (epsW ^ 2 * frobSq4 (actLeg3Conj B₁' (actLeg4Conj B₂' T₀))) :=
                mul_le_mul_of_nonneg_left (frobSq4_actLeg2_le _ _ (hdA_bd f₂) _) (by positivity)
          _ ≤ (1 / a) * (epsW ^ 2 * ((1 / a) * frobSq4 (actLeg4Conj B₂' T₀))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (frobSq4_actLeg3Conj_le _ _ (hopc (W_hat g₁)) _) (sq_nonneg _)) (by positivity)
          _ ≤ (1 / a) * (epsW ^ 2 * ((1 / a) * ((1 / a) * frobSq4 T₀))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (frobSq4_actLeg4Conj_le _ _ (hopc (W_hat g₂)) _)
                    (by positivity)) (by positivity)) (by positivity)
          _ = epsW ^ 2 * (1 / a) ^ 3 * frobSq4 T₀ := by ring
      have hE₃_bd : Real.sqrt (frobSq4 E₃) ≤
          (1 / a ^ 2) * (e₀ / (2 * a)) * Real.sqrt (frobSq4 T₀) := by
        apply hE_diff_bd
        unfold E₃
        calc
          frobSq4 (actLeg1 A₁ (actLeg2 A₂ (actLeg3Conj dB₁ (actLeg4Conj B₂' T₀))))
              ≤ (1 / a) * frobSq4 (actLeg2 A₂ (actLeg3Conj dB₁ (actLeg4Conj B₂' T₀))) :=
                frobSq4_actLeg1_le _ _ (hop (W f₁)) _
          _ ≤ (1 / a) * ((1 / a) * frobSq4 (actLeg3Conj dB₁ (actLeg4Conj B₂' T₀))) :=
                mul_le_mul_of_nonneg_left (frobSq4_actLeg2_le _ _ (hop (W f₂)) _) (by positivity)
          _ ≤ (1 / a) * ((1 / a) * (epsW ^ 2 * frobSq4 (actLeg4Conj B₂' T₀))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (frobSq4_actLeg3Conj_le _ _ (hdB_bd g₁) _) (by positivity)) (by positivity)
          _ ≤ (1 / a) * ((1 / a) * (epsW ^ 2 * ((1 / a) * frobSq4 T₀))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (frobSq4_actLeg4Conj_le _ _ (hopc (W_hat g₂)) _)
                    (sq_nonneg _)) (by positivity)) (by positivity)
          _ = epsW ^ 2 * (1 / a) ^ 3 * frobSq4 T₀ := by ring
      have hE₄_bd : Real.sqrt (frobSq4 E₄) ≤
          (1 / a ^ 2) * (e₀ / (2 * a)) * Real.sqrt (frobSq4 T₀) := by
        apply hE_diff_bd
        unfold E₄
        calc
          frobSq4 (actLeg1 A₁ (actLeg2 A₂ (actLeg3Conj B₁ (actLeg4Conj dB₂ T₀))))
              ≤ (1 / a) * frobSq4 (actLeg2 A₂ (actLeg3Conj B₁ (actLeg4Conj dB₂ T₀))) :=
                frobSq4_actLeg1_le _ _ (hop (W f₁)) _
          _ ≤ (1 / a) * ((1 / a) * frobSq4 (actLeg3Conj B₁ (actLeg4Conj dB₂ T₀))) :=
                mul_le_mul_of_nonneg_left (frobSq4_actLeg2_le _ _ (hop (W f₂)) _) (by positivity)
          _ ≤ (1 / a) * ((1 / a) * ((1 / a) * frobSq4 (actLeg4Conj dB₂ T₀))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (frobSq4_actLeg3Conj_le _ _ (hopc (W g₁)) _) (by positivity)) (by positivity)
          _ ≤ (1 / a) * ((1 / a) * ((1 / a) * (epsW ^ 2 * frobSq4 T₀))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (frobSq4_actLeg4Conj_le _ _ (hdB_bd g₂) _)
                    (by positivity)) (by positivity)) (by positivity)
          _ = epsW ^ 2 * (1 / a) ^ 3 * frobSq4 T₀ := by ring
      have htot4 : Real.sqrt (frobSq4 (fun i₁ i₂ j₁ j₂ =>
          ((whiten W_hat K_hat).b4 k).val i₁ i₂ j₁ j₂ -
            ((whiten W K).b4 k).val i₁ i₂ j₁ j₂)) ≤
          (1 / a ^ 2) * (e₄ k + (4 * e₀ / (2 * a)) * Real.sqrt (frobSq4 T₀)) := by
        have hrew : (fun i₁ i₂ j₁ j₂ => ((whiten W_hat K_hat).b4 k).val i₁ i₂ j₁ j₂ -
            ((whiten W K).b4 k).val i₁ i₂ j₁ j₂) =
            fun i₁ i₂ j₁ j₂ => E₀ i₁ i₂ j₁ j₂ + E₁ i₁ i₂ j₁ j₂ + E₂ i₁ i₂ j₁ j₂ +
              E₃ i₁ i₂ j₁ j₂ + E₄ i₁ i₂ j₁ j₂ := by
          funext i₁ i₂ j₁ j₂; exact hsplit4 i₁ i₂ j₁ j₂
        rw [hrew]
        have ht1 := hmink4 (fun i₁ i₂ j₁ j₂ => E₀ i₁ i₂ j₁ j₂ + E₁ i₁ i₂ j₁ j₂ +
          E₂ i₁ i₂ j₁ j₂ + E₃ i₁ i₂ j₁ j₂) E₄
        have ht2 := hmink4 (fun i₁ i₂ j₁ j₂ => E₀ i₁ i₂ j₁ j₂ + E₁ i₁ i₂ j₁ j₂ +
          E₂ i₁ i₂ j₁ j₂) E₃
        have ht3 := hmink4 (fun i₁ i₂ j₁ j₂ => E₀ i₁ i₂ j₁ j₂ + E₁ i₁ i₂ j₁ j₂) E₂
        have ht4 := hmink4 E₀ E₁
        have hsum_le : Real.sqrt (frobSq4 (fun i₁ i₂ j₁ j₂ => E₀ i₁ i₂ j₁ j₂ +
            E₁ i₁ i₂ j₁ j₂ + E₂ i₁ i₂ j₁ j₂ + E₃ i₁ i₂ j₁ j₂ + E₄ i₁ i₂ j₁ j₂)) ≤
            (1 / a ^ 2) * e₄ k +
              4 * ((1 / a ^ 2) * (e₀ / (2 * a)) * Real.sqrt (frobSq4 T₀)) := by
          linarith
        exact hsum_le.trans (le_of_eq (by ring))
      have hfrob4_nn : ∀ X : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ, 0 ≤ frobSq4 X := fun X => by
        unfold frobSq4
        exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
          Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))))
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htot4 2
      rw [Real.sq_sqrt (hfrob4_nn _), mul_pow] at hsq
      have hpow4 : (1 / a ^ 2) ^ 2 = a ^ (-4 : ℝ) := by
        rw [(by norm_num : (-4 : ℝ) = -((4 : ℕ) : ℝ)), Real.rpow_neg ha.le, Real.rpow_natCast,
          one_div, inv_pow]
        ring
      rwa [hpow4] at hsq
    unfold stackNorm stackSqNorm subList
    apply Real.sqrt_le_sqrt
    exact add_le_add (Finset.sum_le_sum (fun k _ => hb2_err k))
      (Finset.sum_le_sum (fun k _ => hb4_err k))
/-- Standard 4-angle `U(2)` parameterization `(φ, ψ, θ, χ)`. -/
noncomputable def paramU2 (φ ψ θ χ : ℝ) : Fin 2 → Fin 2 → ℂ :=
  mat2C (Complex.exp (Complex.I * (φ : ℂ)) * (Real.cos θ : ℂ))
    (-Complex.exp (Complex.I * (χ : ℂ)) * Complex.exp (-Complex.I * (ψ : ℂ)) *
      (Real.sin θ : ℂ))
    (Complex.exp (Complex.I * (ψ : ℂ)) * (Real.sin θ : ℂ))
    (Complex.exp (Complex.I * (χ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) * (Real.cos θ : ℂ))

lemma paramU2_unitary (φ ψ θ χ : ℝ) : IsUnitary2C (paramU2 φ ψ θ χ) := by
  have hconj : ∀ t : ℝ, starRingEnd ℂ (Complex.exp (Complex.I * (t : ℂ))) =
      Complex.exp (-Complex.I * (t : ℂ)) := fun t => by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hconj_neg : ∀ t : ℝ, starRingEnd ℂ (Complex.exp (-Complex.I * (t : ℂ))) =
      Complex.exp (Complex.I * (t : ℂ)) := fun t => by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hmul_inv : ∀ t : ℝ,
      Complex.exp (Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * (t : ℂ)) = 1 := fun t => by
    rw [← Complex.exp_add]
    have h0 : Complex.I * (t : ℂ) + -Complex.I * (t : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  have hsc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    norm_cast
    rw [add_comm]
    exact Real.sin_sq_add_cos_sq θ
  refine ⟨?_, ?_⟩
  · rw [mat2C_eq_iff]
    unfold cMatMul adjoint2C paramU2 id2C mat2C
    simp only [Fin.sum_univ_two, Fin.isValue, map_mul, map_neg, Complex.conj_ofReal,
      hconj, hconj_neg]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc
        Complex.exp (-Complex.I * (φ : ℂ)) * (Real.cos θ : ℂ) *
            (Complex.exp (Complex.I * (φ : ℂ)) * (Real.cos θ : ℂ)) +
          Complex.exp (-Complex.I * (ψ : ℂ)) * (Real.sin θ : ℂ) *
            (Complex.exp (Complex.I * (ψ : ℂ)) * (Real.sin θ : ℂ))
            = (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ))) *
                (Real.cos θ : ℂ) ^ 2 +
              (Complex.exp (Complex.I * (ψ : ℂ)) * Complex.exp (-Complex.I * (ψ : ℂ))) *
                (Real.sin θ : ℂ) ^ 2 := by ring
        _ = 1 * (Real.cos θ : ℂ) ^ 2 + 1 * (Real.sin θ : ℂ) ^ 2 := by rw [hmul_inv, hmul_inv]
        _ = 1 := by rw [one_mul, one_mul, hsc]
    · ring
    · ring
    · calc
        -Complex.exp (-Complex.I * (χ : ℂ)) * Complex.exp (Complex.I * (ψ : ℂ)) *
            (Real.sin θ : ℂ) *
            (-Complex.exp (Complex.I * (χ : ℂ)) * Complex.exp (-Complex.I * (ψ : ℂ)) *
              (Real.sin θ : ℂ)) +
          Complex.exp (-Complex.I * (χ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) *
            (Real.cos θ : ℂ) *
            (Complex.exp (Complex.I * (χ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) *
              (Real.cos θ : ℂ))
            = (Complex.exp (Complex.I * (χ : ℂ)) * Complex.exp (-Complex.I * (χ : ℂ))) *
                ((Complex.exp (Complex.I * (ψ : ℂ)) * Complex.exp (-Complex.I * (ψ : ℂ))) *
                  (Real.sin θ : ℂ) ^ 2 +
                (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ))) *
                  (Real.cos θ : ℂ) ^ 2) := by ring
        _ = 1 * (1 * (Real.sin θ : ℂ) ^ 2 + 1 * (Real.cos θ : ℂ) ^ 2) := by
              rw [hmul_inv, hmul_inv, hmul_inv]
        _ = 1 := by rw [one_mul, one_mul, one_mul, add_comm, hsc]
  · rw [mat2C_eq_iff]
    unfold cMatMul adjoint2C paramU2 id2C mat2C
    simp only [Fin.sum_univ_two, Fin.isValue, map_mul, map_neg, Complex.conj_ofReal,
      hconj, hconj_neg]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc
        Complex.exp (Complex.I * (φ : ℂ)) * (Real.cos θ : ℂ) *
            (Complex.exp (-Complex.I * (φ : ℂ)) * (Real.cos θ : ℂ)) +
          -Complex.exp (Complex.I * (χ : ℂ)) * Complex.exp (-Complex.I * (ψ : ℂ)) *
            (Real.sin θ : ℂ) *
            (-Complex.exp (-Complex.I * (χ : ℂ)) * Complex.exp (Complex.I * (ψ : ℂ)) *
              (Real.sin θ : ℂ))
            = (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ))) *
                (Real.cos θ : ℂ) ^ 2 +
              (Complex.exp (Complex.I * (χ : ℂ)) * Complex.exp (-Complex.I * (χ : ℂ))) *
                (Complex.exp (Complex.I * (ψ : ℂ)) * Complex.exp (-Complex.I * (ψ : ℂ))) *
                (Real.sin θ : ℂ) ^ 2 := by ring
        _ = 1 := by rw [hmul_inv, hmul_inv, hmul_inv]; ring_nf; exact hsc
    · calc
        Complex.exp (Complex.I * (φ : ℂ)) * (Real.cos θ : ℂ) *
            (Complex.exp (-Complex.I * (ψ : ℂ)) * (Real.sin θ : ℂ)) +
          -Complex.exp (Complex.I * (χ : ℂ)) * Complex.exp (-Complex.I * (ψ : ℂ)) *
            (Real.sin θ : ℂ) *
            (Complex.exp (-Complex.I * (χ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) *
              (Real.cos θ : ℂ))
            = (1 - Complex.exp (Complex.I * (χ : ℂ)) * Complex.exp (-Complex.I * (χ : ℂ))) *
                Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (ψ : ℂ)) *
                (Real.cos θ : ℂ) * (Real.sin θ : ℂ) := by ring
        _ = 0 := by rw [hmul_inv, sub_self, zero_mul, zero_mul, zero_mul, zero_mul]
    · calc
        Complex.exp (Complex.I * (ψ : ℂ)) * (Real.sin θ : ℂ) *
            (Complex.exp (-Complex.I * (φ : ℂ)) * (Real.cos θ : ℂ)) +
          Complex.exp (Complex.I * (χ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) *
            (Real.cos θ : ℂ) *
            (-Complex.exp (-Complex.I * (χ : ℂ)) * Complex.exp (Complex.I * (ψ : ℂ)) *
              (Real.sin θ : ℂ))
            = (1 - Complex.exp (Complex.I * (χ : ℂ)) * Complex.exp (-Complex.I * (χ : ℂ))) *
                Complex.exp (Complex.I * (ψ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) *
                (Real.sin θ : ℂ) * (Real.cos θ : ℂ) := by ring
        _ = 0 := by rw [hmul_inv, sub_self, zero_mul, zero_mul, zero_mul, zero_mul]
    · calc
        Complex.exp (Complex.I * (ψ : ℂ)) * (Real.sin θ : ℂ) *
            (Complex.exp (-Complex.I * (ψ : ℂ)) * (Real.sin θ : ℂ)) +
          Complex.exp (Complex.I * (χ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) *
            (Real.cos θ : ℂ) *
            (Complex.exp (-Complex.I * (χ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) *
              (Real.cos θ : ℂ))
            = (Complex.exp (Complex.I * (ψ : ℂ)) * Complex.exp (-Complex.I * (ψ : ℂ))) *
                (Real.sin θ : ℂ) ^ 2 +
              (Complex.exp (Complex.I * (χ : ℂ)) * Complex.exp (-Complex.I * (χ : ℂ))) *
                (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ))) *
                (Real.cos θ : ℂ) ^ 2 := by ring
        _ = 1 := by
              rw [hmul_inv, hmul_inv, hmul_inv]
              ring_nf
              rw [add_comm]
              exact hsc

lemma unitary_eq_paramU2 (U : Fin 2 → Fin 2 → ℂ) (hU : IsUnitary2C U) :
    ∃ φ ψ χ θ : ℝ, 0 ≤ φ ∧ φ < 2 * Real.pi ∧ 0 ≤ ψ ∧ ψ < 2 * Real.pi ∧
      0 ≤ χ ∧ χ < 2 * Real.pi ∧ 0 ≤ θ ∧ θ ≤ Real.pi / 2 ∧ U = paramU2 φ ψ θ χ := by
  let anglePos : ℂ → ℝ := fun z => if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi
  have hangle_range : ∀ z : ℂ, 0 ≤ anglePos z ∧ anglePos z < 2 * Real.pi := by
    intro z
    unfold anglePos
    have hlt := Complex.neg_pi_lt_arg z
    have hle := Complex.arg_le_pi z
    by_cases h0 : 0 ≤ z.arg
    · have hite : (if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi) = z.arg := by simp [h0]
      rw [hite]
      exact ⟨h0, by linarith [Real.pi_pos]⟩
    · have hite : (if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi) = z.arg + 2 * Real.pi := by
        simp [h0]
      rw [hite]
      exact ⟨by linarith [Real.pi_pos], by linarith⟩
  have hpolar : ∀ z : ℂ, z = Complex.exp (Complex.I * (anglePos z : ℂ)) * (‖z‖ : ℂ) := by
    intro z
    have hbase : (‖z‖ : ℂ) * Complex.exp (z.arg * Complex.I) = z :=
      Complex.norm_mul_exp_arg_mul_I z
    have hexp_eq :
        Complex.exp (Complex.I * (anglePos z : ℂ)) = Complex.exp (z.arg * Complex.I) := by
      unfold anglePos
      by_cases h0 : 0 ≤ z.arg
      · have hite : (if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi) = z.arg := by simp [h0]
        rw [hite, mul_comm]
      · have hite : (if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi) = z.arg + 2 * Real.pi := by
          simp [h0]
        rw [hite]
        have hrew : Complex.I * ((z.arg + 2 * Real.pi : ℝ) : ℂ) =
            z.arg * Complex.I + 2 * (Real.pi : ℂ) * Complex.I := by
          push_cast; ring
        rw [hrew, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp_eq, mul_comm, hbase]
  have hcol0 : ‖U 0 0‖ ^ 2 + ‖U 1 0‖ ^ 2 = 1 := by
    have h0 := congrArg Complex.re (congrFun (congrFun hU.1 0) 0)
    unfold cMatMul adjoint2C id2C mat2C at h0
    simp only [Fin.sum_univ_two, Fin.isValue, Complex.add_re, Complex.one_re] at h0
    have hns : ∀ z : ℂ, (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := fun z => by
      have h : starRingEnd ℂ z * z = (Complex.normSq z : ℂ) := by rw [mul_comm, Complex.mul_conj]
      rw [h, Complex.ofReal_re, Complex.sq_norm]
    rw [hns, hns] at h0
    exact h0
  have hr0_nn : 0 ≤ ‖U 0 0‖ := norm_nonneg _
  have hr0_le1 : ‖U 0 0‖ ≤ 1 := by nlinarith [sq_nonneg ‖U 1 0‖]
  let θ : ℝ := Real.arccos ‖U 0 0‖
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθpi : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hr0_nn
  have hcosθ : Real.cos θ = ‖U 0 0‖ := Real.cos_arccos (by linarith) hr0_le1
  have hsinθ : Real.sin θ = ‖U 1 0‖ := by
    unfold θ
    rw [Real.sin_arccos]
    have h1 : 1 - ‖U 0 0‖ ^ 2 = ‖U 1 0‖ ^ 2 := by linarith
    rw [h1, Real.sqrt_sq (norm_nonneg _)]
  let φ : ℝ := anglePos (U 0 0)
  let ψ : ℝ := anglePos (U 1 0)
  let zdet : ℂ := U 0 0 * U 1 1 - U 1 0 * U 0 1
  have hcol1_rel : U 0 1 = zdet * (-starRingEnd ℂ (U 1 0)) ∧
      U 1 1 = zdet * starRingEnd ℂ (U 0 0) := by
    have h00_id : U 0 0 * starRingEnd ℂ (U 0 0) + U 1 0 * starRingEnd ℂ (U 1 0) = 1 := by
      have h := congrFun (congrFun hU.1 0) 0
      unfold cMatMul adjoint2C id2C mat2C at h
      simpa only [Fin.sum_univ_two, Fin.isValue, mul_comm] using h
    have h01_id : starRingEnd ℂ (U 0 0) * U 0 1 + starRingEnd ℂ (U 1 0) * U 1 1 = 0 := by
      have h := congrFun (congrFun hU.1 0) 1
      unfold cMatMul adjoint2C id2C mat2C at h
      simpa only [Fin.sum_univ_two, Fin.isValue] using h
    refine ⟨?_, ?_⟩
    · symm
      calc
        zdet * (-starRingEnd ℂ (U 1 0))
            = -U 0 0 * (starRingEnd ℂ (U 1 0) * U 1 1) +
                U 1 0 * starRingEnd ℂ (U 1 0) * U 0 1 := by unfold zdet; ring
        _ = -U 0 0 * (-(starRingEnd ℂ (U 0 0) * U 0 1)) +
              U 1 0 * starRingEnd ℂ (U 1 0) * U 0 1 := by
            have hsub : starRingEnd ℂ (U 1 0) * U 1 1 = -(starRingEnd ℂ (U 0 0) * U 0 1) :=
              eq_neg_of_add_eq_zero_right h01_id
            rw [hsub]
        _ = (U 0 0 * starRingEnd ℂ (U 0 0) + U 1 0 * starRingEnd ℂ (U 1 0)) * U 0 1 := by ring
        _ = U 0 1 := by rw [h00_id, one_mul]
    · symm
      calc
        zdet * starRingEnd ℂ (U 0 0)
            = U 0 0 * starRingEnd ℂ (U 0 0) * U 1 1 -
                U 1 0 * (starRingEnd ℂ (U 0 0) * U 0 1) := by unfold zdet; ring
        _ = U 0 0 * starRingEnd ℂ (U 0 0) * U 1 1 -
              U 1 0 * (-(starRingEnd ℂ (U 1 0) * U 1 1)) := by
            have hsub : starRingEnd ℂ (U 0 0) * U 0 1 = -(starRingEnd ℂ (U 1 0) * U 1 1) :=
              eq_neg_of_add_eq_zero_left h01_id
            rw [hsub]
        _ = (U 0 0 * starRingEnd ℂ (U 0 0) + U 1 0 * starRingEnd ℂ (U 1 0)) * U 1 1 := by ring
        _ = U 1 1 := by rw [h00_id, one_mul]
  have hzdet_norm : ‖zdet‖ = 1 := by
    have hcol1 : ‖U 0 1‖ ^ 2 + ‖U 1 1‖ ^ 2 = 1 := by
      have h1 := congrArg Complex.re (congrFun (congrFun hU.1 1) 1)
      unfold cMatMul adjoint2C id2C mat2C at h1
      simp only [Fin.sum_univ_two, Fin.isValue, Complex.add_re, Complex.one_re] at h1
      have hns : ∀ z : ℂ, (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := fun z => by
        have h : starRingEnd ℂ z * z = (Complex.normSq z : ℂ) := by rw [mul_comm, Complex.mul_conj]
        rw [h, Complex.ofReal_re, Complex.sq_norm]
      rw [hns, hns] at h1
      exact h1
    have hsq : ‖zdet‖ ^ 2 = 1 := by
      calc
        ‖zdet‖ ^ 2 = ‖zdet‖ ^ 2 * (‖U 0 0‖ ^ 2 + ‖U 1 0‖ ^ 2) := by rw [hcol0, mul_one]
        _ = ‖zdet * (-starRingEnd ℂ (U 1 0))‖ ^ 2 + ‖zdet * starRingEnd ℂ (U 0 0)‖ ^ 2 := by
            rw [norm_mul, norm_mul, norm_neg, Complex.norm_conj, Complex.norm_conj]; ring
        _ = ‖U 0 1‖ ^ 2 + ‖U 1 1‖ ^ 2 := by rw [← hcol1_rel.1, ← hcol1_rel.2]
        _ = 1 := hcol1
    nlinarith [norm_nonneg zdet]
  let χ : ℝ := anglePos zdet
  have hconj_exp : ∀ t : ℝ, starRingEnd ℂ (Complex.exp (Complex.I * (t : ℂ))) =
      Complex.exp (-Complex.I * (t : ℂ)) := fun t => by
    rw [← Complex.exp_conj]
    congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  refine ⟨φ, ψ, χ, θ, (hangle_range _).1, (hangle_range _).2, (hangle_range _).1,
    (hangle_range _).2, (hangle_range _).1, (hangle_range _).2, hθ0, hθpi, ?_⟩
  rw [mat2C_eq_iff]
  unfold paramU2 mat2C
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcosθ]; exact hpolar (U 0 0)
  · rw [hcol1_rel.1]
    have hz : zdet = Complex.exp (Complex.I * (χ : ℂ)) := by
      have hp := hpolar zdet; rw [hzdet_norm, Complex.ofReal_one, mul_one] at hp; exact hp
    have hu10 : U 1 0 = Complex.exp (Complex.I * (ψ : ℂ)) * (Real.sin θ : ℂ) := by
      rw [hsinθ]; exact hpolar (U 1 0)
    rw [hz, hu10, map_mul, Complex.conj_ofReal, hconj_exp ψ]
    ring
  · rw [hsinθ]; exact hpolar (U 1 0)
  · rw [hcol1_rel.2]
    have hz : zdet = Complex.exp (Complex.I * (χ : ℂ)) := by
      have hp := hpolar zdet; rw [hzdet_norm, Complex.ofReal_one, mul_one] at hp; exact hp
    have hu00 : U 0 0 = Complex.exp (Complex.I * (φ : ℂ)) * (Real.cos θ : ℂ) := by
      rw [hcosθ]; exact hpolar (U 0 0)
    rw [hz, hu00, map_mul, Complex.conj_ofReal, hconj_exp φ]
    ring

lemma grid_snap_circle (k : ℕ) (hk : 0 < k) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 2 * Real.pi) :
    ∃ j : Fin k, ∃ x' : ℝ, |x - x'| ≤ Real.pi / (k : ℝ) ∧
      Complex.exp (Complex.I * (x' : ℂ)) =
        Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let s : ℝ := (k : ℝ) * x / (2 * Real.pi)
  have hs0 : 0 ≤ s := by unfold s; positivity
  have hs_lt : s < (k : ℝ) := by
    unfold s
    rw [div_lt_iff₀ (mul_pos two_pos Real.pi_pos)]
    nlinarith
  let m : ℕ := Nat.floor (s + 1 / 2)
  have hm_ge : (m : ℝ) ≤ s + 1 / 2 := Nat.floor_le (by linarith)
  have hm_lt : s + 1 / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm_le_k : m ≤ k := by
    have h1 : (m : ℝ) < (k : ℝ) + 1 := by linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast h1)
  have hm_diff : |s - (m : ℝ)| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  let x' : ℝ := 2 * Real.pi * (m : ℝ) / (k : ℝ)
  have hx_diff : |x - x'| ≤ Real.pi / (k : ℝ) := by
    have hrew : x - x' = (2 * Real.pi / (k : ℝ)) * (s - (m : ℝ)) := by
      unfold s x'; field_simp [hk_pos.ne', Real.pi_pos.ne']
    rw [hrew, abs_mul, abs_of_pos (div_pos (mul_pos two_pos Real.pi_pos) hk_pos)]
    have hmul := mul_le_mul_of_nonneg_left hm_diff
      (le_of_lt (div_pos (mul_pos two_pos Real.pi_pos) hk_pos))
    have heq : 2 * Real.pi / (k : ℝ) * (1 / 2) = Real.pi / (k : ℝ) := by ring
    rwa [heq] at hmul
  by_cases hmk : m = k
  · refine ⟨⟨0, hk⟩, x', hx_diff, ?_⟩
    unfold x'
    rw [hmk]
    have h2pi : Complex.I * ((2 * Real.pi * (k : ℝ) / (k : ℝ) : ℝ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I := by
      have hkc : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      push_cast; field_simp [hkc]
    rw [h2pi, Complex.exp_two_pi_mul_I]
    simp only [Nat.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, Complex.exp_zero]
  · have hm_lt_k : m < k := lt_of_le_of_ne hm_le_k hmk
    exact ⟨⟨m, hm_lt_k⟩, x', hx_diff, rfl⟩

lemma grid_snap_quarter (k : ℕ) (hk : 0 < k) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2) :
    ∃ j : Fin (k + 1), |θ - Real.pi * (j : ℝ) / (2 * (k : ℝ))| ≤ Real.pi / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let s : ℝ := 2 * (k : ℝ) * θ / Real.pi
  have hs0 : 0 ≤ s := by unfold s; positivity
  have hs_le : s ≤ (k : ℝ) := by
    unfold s
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith
  let m : ℕ := Nat.floor (s + 1 / 2)
  have hm_ge : (m : ℝ) ≤ s + 1 / 2 := Nat.floor_le (by linarith)
  have hm_lt : s + 1 / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm_le_k : m ≤ k := by
    have h1 : (m : ℝ) < (k : ℝ) + 1 := by linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast h1)
  have hm_diff : |s - (m : ℝ)| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  refine ⟨⟨m, Nat.lt_succ_of_le hm_le_k⟩, ?_⟩
  have hrew : θ - Real.pi * (m : ℝ) / (2 * (k : ℝ)) =
      (Real.pi / (2 * (k : ℝ))) * (s - (m : ℝ)) := by
    unfold s; field_simp [hk_pos.ne', Real.pi_pos.ne']
  rw [hrew, abs_mul, abs_of_pos (div_pos Real.pi_pos (mul_pos two_pos hk_pos))]
  have hmul := mul_le_mul_of_nonneg_left hm_diff
    (le_of_lt (div_pos Real.pi_pos (mul_pos two_pos hk_pos)))
  have hle : Real.pi / (2 * (k : ℝ)) * (1 / 2) ≤ Real.pi / (k : ℝ) := by
    have h0 : 0 ≤ Real.pi / (k : ℝ) := by positivity
    have hmul_eq : Real.pi / (2 * (k : ℝ)) * (1 / 2) = (1 / 4) * (Real.pi / (k : ℝ)) := by ring
    linarith
  exact hmul.trans hle

lemma paramU2_perturbation_bound (φ ψ θ χ φ' ψ' θ' χ' δ : ℝ) (hδ : 0 ≤ δ)
    (hφ : |φ - φ'| ≤ δ) (hψ : |ψ - ψ'| ≤ δ) (hθ : |θ - θ'| ≤ δ) (hχ : |χ - χ'| ≤ δ) :
    frobNorm2C (fun i j => paramU2 φ ψ θ χ i j - paramU2 φ' ψ' θ' χ' i j) ≤ 5 * δ := by
  have hexp_diff : ∀ α β : ℝ, ‖Complex.exp (Complex.I * (α : ℂ)) -
      Complex.exp (Complex.I * (β : ℂ))‖ ≤ |α - β| := by
    intro α β
    have hrew : Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ)) =
        Complex.exp (Complex.I * (β : ℂ)) *
          (Complex.exp (Complex.I * ((α - β : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      push_cast; ring_nf
    rw [hrew, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := α - β)
  have hexp_neg_diff : ∀ α β : ℝ, ‖Complex.exp (-Complex.I * (α : ℂ)) -
      Complex.exp (-Complex.I * (β : ℂ))‖ ≤ |α - β| := by
    intro α β
    have h1 : Complex.exp (-Complex.I * (α : ℂ)) = Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) := by
      push_cast; ring_nf
    have h2 : Complex.exp (-Complex.I * (β : ℂ)) = Complex.exp (Complex.I * ((-β : ℝ) : ℂ)) := by
      push_cast; ring_nf
    rw [h1, h2]
    calc
      ‖Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) - Complex.exp (Complex.I * ((-β : ℝ) : ℂ))‖
          ≤ |-α - -β| := hexp_diff (-α) (-β)
      _ = |α - β| := by rw [(by ring : (-α - -β) = -(α - β)), abs_neg]
  have htrig_sq : (Real.cos θ - Real.cos θ') ^ 2 + (Real.sin θ - Real.sin θ') ^ 2 ≤ δ ^ 2 := by
    have hcos_id : (Real.cos θ - Real.cos θ') ^ 2 + (Real.sin θ - Real.sin θ') ^ 2 =
        2 * (1 - Real.cos (θ - θ')) := by
      rw [Real.cos_sub]
      linarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq θ']
    have hhalf : 1 - Real.cos (θ - θ') = 2 * Real.sin ((θ - θ') / 2) ^ 2 := by
      have h2 := Real.cos_two_mul_eq_one_sub ((θ - θ') / 2)
      rw [(by ring : 2 * ((θ - θ') / 2) = θ - θ')] at h2
      linarith
    have hsin_bd : Real.sin ((θ - θ') / 2) ^ 2 ≤ ((θ - θ') / 2) ^ 2 := by
      rw [← sq_abs (Real.sin ((θ - θ') / 2)), ← sq_abs ((θ - θ') / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    have hθ_sq : (θ - θ') ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs (θ - θ')]
      exact pow_le_pow_left₀ (abs_nonneg _) hθ 2
    rw [hcos_id, hhalf]
    linarith
  -- Column 1 bound: `√(‖c₁‖² + ‖c₂‖²) ≤ 3 * δ`
  let v1 := fun i : Fin 2 => paramU2 φ ψ θ χ i 0
  let v1_mid := fun i : Fin 2 => paramU2 φ' ψ' θ χ i 0
  let v1' := fun i : Fin 2 => paramU2 φ' ψ' θ' χ' i 0
  have hv1_a : Real.sqrt (Complex.normSq (v1 0 - v1_mid 0) + Complex.normSq (v1 1 - v1_mid 1)) ≤
      2 * δ := by
    have h0 : ‖v1 0 - v1_mid 0‖ ≤ δ := by
      unfold v1 v1_mid paramU2 mat2C
      have hrew : Complex.exp (Complex.I * (φ : ℂ)) * (Real.cos θ : ℂ) -
          Complex.exp (Complex.I * (φ' : ℂ)) * (Real.cos θ : ℂ) =
          (Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (Complex.I * (φ' : ℂ))) *
            (Real.cos θ : ℂ) := by ring
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        ‖Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (Complex.I * (φ' : ℂ))‖ * |Real.cos θ|
            ≤ |φ - φ'| * 1 := mul_le_mul (hexp_diff φ φ') (Real.abs_cos_le_one θ)
              (abs_nonneg _) (abs_nonneg _)
        _ ≤ δ := by linarith
    have h1 : ‖v1 1 - v1_mid 1‖ ≤ δ := by
      unfold v1 v1_mid paramU2 mat2C
      have hrew : Complex.exp (Complex.I * (ψ : ℂ)) * (Real.sin θ : ℂ) -
          Complex.exp (Complex.I * (ψ' : ℂ)) * (Real.sin θ : ℂ) =
          (Complex.exp (Complex.I * (ψ : ℂ)) - Complex.exp (Complex.I * (ψ' : ℂ))) *
            (Real.sin θ : ℂ) := by ring
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        ‖Complex.exp (Complex.I * (ψ : ℂ)) - Complex.exp (Complex.I * (ψ' : ℂ))‖ * |Real.sin θ|
            ≤ |ψ - ψ'| * 1 := mul_le_mul (hexp_diff ψ ψ') (Real.abs_sin_le_one θ)
              (abs_nonneg _) (abs_nonneg _)
        _ ≤ δ := by linarith
    have hsq0 : Complex.normSq (v1 0 - v1_mid 0) ≤ δ ^ 2 := by
      rw [← Complex.sq_norm]; exact pow_le_pow_left₀ (norm_nonneg _) h0 2
    have hsq1 : Complex.normSq (v1 1 - v1_mid 1) ≤ δ ^ 2 := by
      rw [← Complex.sq_norm]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsum : Complex.normSq (v1 0 - v1_mid 0) + Complex.normSq (v1 1 - v1_mid 1) ≤
        (2 * δ) ^ 2 := by linarith [sq_nonneg δ]
    have hrt := Real.sqrt_le_sqrt hsum
    rwa [Real.sqrt_sq (by positivity)] at hrt
  have hv1_b : Real.sqrt (Complex.normSq (v1_mid 0 - v1' 0) +
      Complex.normSq (v1_mid 1 - v1' 1)) ≤ δ := by
    have h0 : Complex.normSq (v1_mid 0 - v1' 0) = (Real.cos θ - Real.cos θ') ^ 2 := by
      unfold v1_mid v1' paramU2 mat2C
      have hrew : Complex.exp (Complex.I * (φ' : ℂ)) * (Real.cos θ : ℂ) -
          Complex.exp (Complex.I * (φ' : ℂ)) * (Real.cos θ' : ℂ) =
          Complex.exp (Complex.I * (φ' : ℂ)) * ((Real.cos θ - Real.cos θ' : ℝ) : ℂ) := by
        push_cast; ring
      rw [hrew, Complex.normSq_mul, ← Complex.sq_norm, Complex.norm_exp_I_mul_ofReal, one_pow,
        one_mul, Complex.normSq_ofReal, sq]
    have h1 : Complex.normSq (v1_mid 1 - v1' 1) = (Real.sin θ - Real.sin θ') ^ 2 := by
      unfold v1_mid v1' paramU2 mat2C
      have hrew : Complex.exp (Complex.I * (ψ' : ℂ)) * (Real.sin θ : ℂ) -
          Complex.exp (Complex.I * (ψ' : ℂ)) * (Real.sin θ' : ℂ) =
          Complex.exp (Complex.I * (ψ' : ℂ)) * ((Real.sin θ - Real.sin θ' : ℝ) : ℂ) := by
        push_cast; ring
      rw [hrew, Complex.normSq_mul, ← Complex.sq_norm, Complex.norm_exp_I_mul_ofReal, one_pow,
        one_mul, Complex.normSq_ofReal, sq]
    rw [h0, h1]
    have hrt := Real.sqrt_le_sqrt htrig_sq
    rwa [Real.sqrt_sq hδ] at hrt
  have hcol1_sq : Complex.normSq (v1 0 - v1' 0) + Complex.normSq (v1 1 - v1' 1) ≤ (3 * δ) ^ 2 := by
    let a : Fin 2 → ℂ := fun i => v1 i - v1_mid i
    let b : Fin 2 → ℂ := fun i => v1_mid i - v1' i
    have hmink := minkowski_fin_complex a b
    simp only [Fin.sum_univ_two, Fin.isValue] at hmink
    have hrew : (fun i : Fin 2 => a i + b i) = fun i => v1 i - v1' i := funext fun i => by
      unfold a b; ring
    have hrt_le : Real.sqrt (Complex.normSq (v1 0 - v1' 0) + Complex.normSq (v1 1 - v1' 1)) ≤
        3 * δ := by
      calc
        Real.sqrt (Complex.normSq (v1 0 - v1' 0) + Complex.normSq (v1 1 - v1' 1))
            = Real.sqrt (Complex.normSq (a 0 + b 0) + Complex.normSq (a 1 + b 1)) := by
              unfold a b; ring_nf
        _ ≤ Real.sqrt (Complex.normSq (a 0) + Complex.normSq (a 1)) +
              Real.sqrt (Complex.normSq (b 0) + Complex.normSq (b 1)) := hmink
        _ ≤ 2 * δ + δ := add_le_add hv1_a hv1_b
        _ = 3 * δ := by ring
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt_le 2
    rwa [Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))] at hsq
  -- Column 2 bound: `‖c2(φ,ψ,θ,χ) - c2(φ',ψ',θ',χ')‖ ≤ 4 * δ`
  let v2 := fun i : Fin 2 => paramU2 φ ψ θ χ i 1
  let v2_m1 := fun i : Fin 2 => paramU2 φ' ψ' θ χ i 1
  let v2_m2 := fun i : Fin 2 => paramU2 φ' ψ' θ' χ i 1
  let v2' := fun i : Fin 2 => paramU2 φ' ψ' θ' χ' i 1
  have hv2_a : Real.sqrt (Complex.normSq (v2 0 - v2_m1 0) + Complex.normSq (v2 1 - v2_m1 1)) ≤
      2 * δ := by
    have h0 : ‖v2 0 - v2_m1 0‖ ≤ δ := by
      unfold v2 v2_m1 paramU2 mat2C
      have hrew : -Complex.exp (Complex.I * (χ : ℂ)) * Complex.exp (-Complex.I * (ψ : ℂ)) *
            (Real.sin θ : ℂ) -
          (-Complex.exp (Complex.I * (χ : ℂ)) * Complex.exp (-Complex.I * (ψ' : ℂ)) *
            (Real.sin θ : ℂ)) =
          -Complex.exp (Complex.I * (χ : ℂ)) *
            (Complex.exp (-Complex.I * (ψ : ℂ)) - Complex.exp (-Complex.I * (ψ' : ℂ))) *
            (Real.sin θ : ℂ) := by ring
      rw [hrew, norm_mul, norm_mul, norm_neg, Complex.norm_exp_I_mul_ofReal, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (hexp_neg_diff ψ ψ') (Real.abs_sin_le_one θ) (abs_nonneg _)
        (abs_nonneg _)).trans (by linarith)
    have h1 : ‖v2 1 - v2_m1 1‖ ≤ δ := by
      unfold v2 v2_m1 paramU2 mat2C
      have hrew : Complex.exp (Complex.I * (χ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) *
            (Real.cos θ : ℂ) -
          Complex.exp (Complex.I * (χ : ℂ)) * Complex.exp (-Complex.I * (φ' : ℂ)) *
            (Real.cos θ : ℂ) =
          Complex.exp (Complex.I * (χ : ℂ)) *
            (Complex.exp (-Complex.I * (φ : ℂ)) - Complex.exp (-Complex.I * (φ' : ℂ))) *
            (Real.cos θ : ℂ) := by ring
      rw [hrew, norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (hexp_neg_diff φ φ') (Real.abs_cos_le_one θ) (abs_nonneg _)
        (abs_nonneg _)).trans (by linarith)
    have hsq0 : Complex.normSq (v2 0 - v2_m1 0) ≤ δ ^ 2 := by
      rw [← Complex.sq_norm]; exact pow_le_pow_left₀ (norm_nonneg _) h0 2
    have hsq1 : Complex.normSq (v2 1 - v2_m1 1) ≤ δ ^ 2 := by
      rw [← Complex.sq_norm]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hrt := Real.sqrt_le_sqrt (by linarith [sq_nonneg δ] :
      Complex.normSq (v2 0 - v2_m1 0) + Complex.normSq (v2 1 - v2_m1 1) ≤ (2 * δ) ^ 2)
    rwa [Real.sqrt_sq (by positivity)] at hrt
  have hv2_b : Real.sqrt (Complex.normSq (v2_m1 0 - v2_m2 0) +
      Complex.normSq (v2_m1 1 - v2_m2 1)) ≤ δ := by
    have h0 : Complex.normSq (v2_m1 0 - v2_m2 0) = (Real.sin θ - Real.sin θ') ^ 2 := by
      unfold v2_m1 v2_m2 paramU2 mat2C
      have hrew : -Complex.exp (Complex.I * (χ : ℂ)) * Complex.exp (-Complex.I * (ψ' : ℂ)) *
            (Real.sin θ : ℂ) -
          (-Complex.exp (Complex.I * (χ : ℂ)) * Complex.exp (-Complex.I * (ψ' : ℂ)) *
            (Real.sin θ' : ℂ)) =
          (-Complex.exp (Complex.I * (χ : ℂ)) *
            Complex.exp (Complex.I * ((-ψ' : ℝ) : ℂ))) *
            ((Real.sin θ - Real.sin θ' : ℝ) : ℂ) := by push_cast; ring
      rw [hrew, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_neg, ← Complex.sq_norm,
        ← Complex.sq_norm, Complex.norm_exp_I_mul_ofReal, Complex.norm_exp_I_mul_ofReal,
        one_pow, one_mul, one_mul, Complex.normSq_ofReal, sq]
    have h1 : Complex.normSq (v2_m1 1 - v2_m2 1) = (Real.cos θ - Real.cos θ') ^ 2 := by
      unfold v2_m1 v2_m2 paramU2 mat2C
      have hrew : Complex.exp (Complex.I * (χ : ℂ)) * Complex.exp (-Complex.I * (φ' : ℂ)) *
            (Real.cos θ : ℂ) -
          Complex.exp (Complex.I * (χ : ℂ)) * Complex.exp (-Complex.I * (φ' : ℂ)) *
            (Real.cos θ' : ℂ) =
          (Complex.exp (Complex.I * (χ : ℂ)) *
            Complex.exp (Complex.I * ((-φ' : ℝ) : ℂ))) *
            ((Real.cos θ - Real.cos θ' : ℝ) : ℂ) := by push_cast; ring
      rw [hrew, Complex.normSq_mul, Complex.normSq_mul, ← Complex.sq_norm, ← Complex.sq_norm,
        Complex.norm_exp_I_mul_ofReal, Complex.norm_exp_I_mul_ofReal, one_pow, one_mul,
        one_mul, Complex.normSq_ofReal, sq]
    rw [h0, h1]
    have hrt := Real.sqrt_le_sqrt (by linarith :
      (Real.sin θ - Real.sin θ') ^ 2 + (Real.cos θ - Real.cos θ') ^ 2 ≤ δ ^ 2)
    rwa [Real.sqrt_sq hδ] at hrt
  have hv2_c : Real.sqrt (Complex.normSq (v2_m2 0 - v2' 0) +
      Complex.normSq (v2_m2 1 - v2' 1)) ≤ δ := by
    have hunit : (Real.sin θ') ^ 2 + (Real.cos θ') ^ 2 = 1 := Real.sin_sq_add_cos_sq θ'
    have h0 : Complex.normSq (v2_m2 0 - v2' 0) =
        Complex.normSq (Complex.exp (Complex.I * (χ : ℂ)) -
          Complex.exp (Complex.I * (χ' : ℂ))) * (Real.sin θ') ^ 2 := by
      unfold v2_m2 v2' paramU2 mat2C
      have hrew : -Complex.exp (Complex.I * (χ : ℂ)) * Complex.exp (-Complex.I * (ψ' : ℂ)) *
            (Real.sin θ' : ℂ) -
          (-Complex.exp (Complex.I * (χ' : ℂ)) * Complex.exp (-Complex.I * (ψ' : ℂ)) *
            (Real.sin θ' : ℂ)) =
          -(Complex.exp (Complex.I * (χ : ℂ)) - Complex.exp (Complex.I * (χ' : ℂ))) *
            Complex.exp (Complex.I * ((-ψ' : ℝ) : ℂ)) * (Real.sin θ' : ℂ) := by
        push_cast; ring
      rw [hrew, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_neg,
        ← Complex.sq_norm (Complex.exp (Complex.I * ((-ψ' : ℝ) : ℂ))),
        Complex.norm_exp_I_mul_ofReal, one_pow, mul_one, Complex.normSq_ofReal, sq]
    have h1 : Complex.normSq (v2_m2 1 - v2' 1) =
        Complex.normSq (Complex.exp (Complex.I * (χ : ℂ)) -
          Complex.exp (Complex.I * (χ' : ℂ))) * (Real.cos θ') ^ 2 := by
      unfold v2_m2 v2' paramU2 mat2C
      have hrew : Complex.exp (Complex.I * (χ : ℂ)) * Complex.exp (-Complex.I * (φ' : ℂ)) *
            (Real.cos θ' : ℂ) -
          Complex.exp (Complex.I * (χ' : ℂ)) * Complex.exp (-Complex.I * (φ' : ℂ)) *
            (Real.cos θ' : ℂ) =
          (Complex.exp (Complex.I * (χ : ℂ)) - Complex.exp (Complex.I * (χ' : ℂ))) *
            Complex.exp (Complex.I * ((-φ' : ℝ) : ℂ)) * (Real.cos θ' : ℂ) := by
        push_cast; ring
      rw [hrew, Complex.normSq_mul, Complex.normSq_mul,
        ← Complex.sq_norm (Complex.exp (Complex.I * ((-φ' : ℝ) : ℂ))),
        Complex.norm_exp_I_mul_ofReal, one_pow, mul_one, Complex.normSq_ofReal, sq]
    rw [h0, h1, ← mul_add, hunit, mul_one, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]
    exact (hexp_diff χ χ').trans hχ
  have hcol2_sq : Complex.normSq (v2 0 - v2' 0) + Complex.normSq (v2 1 - v2' 1) ≤ (4 * δ) ^ 2 := by
    let a : Fin 2 → ℂ := fun i => v2 i - v2_m1 i
    let b : Fin 2 → ℂ := fun i => v2_m1 i - v2_m2 i
    let c : Fin 2 → ℂ := fun i => v2_m2 i - v2' i
    have ht1 := minkowski_fin_complex (fun i => a i + b i) c
    have ht2 := minkowski_fin_complex a b
    simp only [Fin.sum_univ_two, Fin.isValue] at ht1 ht2
    have hrt_le : Real.sqrt (Complex.normSq (v2 0 - v2' 0) + Complex.normSq (v2 1 - v2' 1)) ≤
        4 * δ := by
      calc
        Real.sqrt (Complex.normSq (v2 0 - v2' 0) + Complex.normSq (v2 1 - v2' 1))
            = Real.sqrt (Complex.normSq ((a 0 + b 0) + c 0) +
                Complex.normSq ((a 1 + b 1) + c 1)) := by
              unfold a b c; ring_nf
        _ ≤ Real.sqrt (Complex.normSq (a 0 + b 0) + Complex.normSq (a 1 + b 1)) +
              Real.sqrt (Complex.normSq (c 0) + Complex.normSq (c 1)) := ht1
        _ ≤ (Real.sqrt (Complex.normSq (a 0) + Complex.normSq (a 1)) +
              Real.sqrt (Complex.normSq (b 0) + Complex.normSq (b 1))) +
              Real.sqrt (Complex.normSq (c 0) + Complex.normSq (c 1)) :=
            add_le_add ht2 (le_refl _)
        _ ≤ (2 * δ + δ) + δ := add_le_add (add_le_add hv2_a hv2_b) hv2_c
        _ = 4 * δ := by ring
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt_le 2
    rwa [Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))] at hsq
  unfold frobNorm2C frobSq2C
  have hsum : Complex.normSq (paramU2 φ ψ θ χ 0 0 - paramU2 φ' ψ' θ' χ' 0 0) +
      Complex.normSq (paramU2 φ ψ θ χ 0 1 - paramU2 φ' ψ' θ' χ' 0 1) +
      Complex.normSq (paramU2 φ ψ θ χ 1 0 - paramU2 φ' ψ' θ' χ' 1 0) +
      Complex.normSq (paramU2 φ ψ θ χ 1 1 - paramU2 φ' ψ' θ' χ' 1 1) ≤ (5 * δ) ^ 2 := by
    change Complex.normSq (v1 0 - v1' 0) + Complex.normSq (v2 0 - v2' 0) +
      Complex.normSq (v1 1 - v1' 1) + Complex.normSq (v2 1 - v2' 1) ≤ (5 * δ) ^ 2
    linarith
  have hrt := Real.sqrt_le_sqrt hsum
  rwa [Real.sqrt_sq (by positivity)] at hrt

/-- **Claim H8 (Finite Unitary Grid Search Tolerance `20 * π / k`)**:
Using `k` grid points on each of `[0, 2π)` (`φ, ψ, χ`) and `k + 1` on `[0, π / 2]` (`θ`),
every `U ∈ U(2)` lies within `5 * π / k` Frobenius norm of a grid matrix `U_grid`. Consequently,
the grid minimum `d_k` over `U_grid^n` satisfies:
`0 ≤ d_k - d(X, Y) ≤ (20 * π / k) * ‖Y‖_stack`. -/
theorem h8_grid_discretization_bound {n m₂ m₄ : ℕ} (k : ℕ) (hk : 0 < k)
    (X Y : WhitenedList n m₂ m₄) :
    let GridMat : Fin k × Fin k × Fin (k + 1) × Fin k → Fin 2 → Fin 2 → ℂ := fun idx =>
      paramU2 (2 * Real.pi * (idx.1 : ℝ) / (k : ℝ)) (2 * Real.pi * (idx.2.1 : ℝ) / (k : ℝ))
        (Real.pi * (idx.2.2.1 : ℝ) / (2 * (k : ℝ)))
        (2 * Real.pi * (idx.2.2.2 : ℝ) / (k : ℝ))
    let d_k := sInf { d : ℝ | ∃ idx : Fin n → Fin k × Fin k × Fin (k + 1) × Fin k,
      d = stackNorm (subList X (unitaryAction (fun f => GridMat (idx f)) Y)) }
    (∀ U : Fin 2 → Fin 2 → ℂ, IsUnitary2C U →
      ∃ idx, frobNorm2C (fun i j => U i j - GridMat idx i j) ≤ 5 * Real.pi / (k : ℝ)) ∧
    0 ≤ d_k - whitenedDist X Y ∧
    d_k - whitenedDist X Y ≤ (20 * Real.pi / (k : ℝ)) * stackNorm Y := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  intro GridMat d_k
  have hgrid_unitary : ∀ idx, IsUnitary2C (GridMat idx) := fun idx => paramU2_unitary _ _ _ _
  have hsnap : ∀ U : Fin 2 → Fin 2 → ℂ, IsUnitary2C U →
      ∃ idx, frobNorm2C (fun i j => U i j - GridMat idx i j) ≤ 5 * Real.pi / (k : ℝ) := by
    intro U hU
    obtain ⟨φ, ψ, χ, θ, hφ0, hφ1, hψ0, hψ1, hχ0, hχ1, hθ0, hθ1, rfl⟩ := unitary_eq_paramU2 U hU
    obtain ⟨jφ, φ', hφ_bd, hφ_exp⟩ := grid_snap_circle k hk φ hφ0 hφ1
    obtain ⟨jψ, ψ', hψ_bd, hψ_exp⟩ := grid_snap_circle k hk ψ hψ0 hψ1
    obtain ⟨jχ, χ', hχ_bd, hχ_exp⟩ := grid_snap_circle k hk χ hχ0 hχ1
    obtain ⟨jθ, hθ_bd⟩ := grid_snap_quarter k hk θ hθ0 hθ1
    let idx := (jφ, jψ, jθ, jχ)
    refine ⟨idx, ?_⟩
    have hconj_eq : ∀ a b : ℝ, Complex.exp (Complex.I * (a : ℂ)) =
        Complex.exp (Complex.I * (b : ℂ)) →
        Complex.exp (-Complex.I * (a : ℂ)) = Complex.exp (-Complex.I * (b : ℂ)) := by
      intro a b hab
      have h := congrArg (starRingEnd ℂ) hab
      rw [← Complex.exp_conj, ← Complex.exp_conj] at h
      have hs : ∀ t : ℝ, starRingEnd ℂ (Complex.I * (t : ℂ)) = -Complex.I * (t : ℂ) := fun t => by
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      rwa [hs a, hs b] at h
    have heq_grid : GridMat idx =
        paramU2 φ' ψ' (Real.pi * (jθ : ℝ) / (2 * (k : ℝ))) χ' := by
      rw [mat2C_eq_iff]
      unfold GridMat paramU2 mat2C idx
      dsimp only
      rw [hφ_exp, hψ_exp, hχ_exp, hconj_eq _ _ hφ_exp, hconj_eq _ _ hψ_exp]
      exact ⟨rfl, rfl, rfl, rfl⟩
    rw [heq_grid]
    have hbd := paramU2_perturbation_bound φ ψ θ χ φ' ψ'
      (Real.pi * (jθ : ℝ) / (2 * (k : ℝ))) χ' (Real.pi / (k : ℝ)) (by positivity)
      hφ_bd hψ_bd hθ_bd hχ_bd
    have h5eq : 5 * (Real.pi / (k : ℝ)) = 5 * Real.pi / (k : ℝ) := by ring
    linarith
  -- Nonempty & finite minimum of `d_k` since `Fin n → Grid` is nonempty (`⟨0⟩`):
  have hS_ne : { d : ℝ | ∃ idx : Fin n → Fin k × Fin k × Fin (k + 1) × Fin k,
      d = stackNorm (subList X (unitaryAction (fun f => GridMat (idx f)) Y)) }.Nonempty :=
    ⟨_, ⟨fun _ => (⟨0, hk⟩, ⟨0, hk⟩, ⟨0, Nat.zero_lt_succ k⟩, ⟨0, hk⟩), rfl⟩⟩
  have hS_bdd : BddBelow { d : ℝ | ∃ idx : Fin n → Fin k × Fin k × Fin (k + 1) × Fin k,
      d = stackNorm (subList X (unitaryAction (fun f => GridMat (idx f)) Y)) } :=
    ⟨0, by rintro d ⟨_, rfl⟩; exact Real.sqrt_nonneg _⟩
  have hd_ge : whitenedDist X Y ≤ d_k := by
    apply le_csInf hS_ne
    rintro d ⟨idx, rfl⟩
    unfold whitenedDist
    exact csInf_le ⟨0, by rintro d' ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _⟩
      ⟨fun f => GridMat (idx f), fun f => hgrid_unitary (idx f), rfl⟩
  refine ⟨hsnap, sub_nonneg.mpr hd_ge, ?_⟩
  obtain ⟨U₀, hU₀, hd_eq⟩ := whitenedDist_attained X Y
  choose idx_fn hidx_bd using fun f => hsnap (U₀ f) (hU₀ f)
  let V : Fin n → Fin 2 → Fin 2 → ℂ := fun f => GridMat (idx_fn f)
  have hV : ∀ f, IsUnitary2C (V f) := fun f => hgrid_unitary (idx_fn f)
  have hdk_le : d_k ≤ stackNorm (subList X (unitaryAction V Y)) :=
    csInf_le hS_bdd ⟨idx_fn, rfl⟩
  have htri := subList_add_cancel X (unitaryAction U₀ Y) (unitaryAction V Y)
  have hstack_diff : stackNorm (subList (unitaryAction U₀ Y) (unitaryAction V Y)) ≤
      (20 * Real.pi / (k : ℝ)) * stackNorm Y := by
    let δ := 5 * Real.pi / (k : ℝ)
    have hδ_nn : 0 ≤ δ := by unfold δ; positivity
    have hΔ_sq : ∀ f, frobSq2C (fun i j => U₀ f i j - V f i j) ≤ δ ^ 2 := fun f => by
      have h := hidx_bd f
      have hsq := pow_le_pow_left₀ (frobNorm2C_nonneg _) h 2
      unfold frobNorm2C at hsq
      rwa [Real.sq_sqrt (frobSq2C_nonneg _)] at hsq
    have hΔ_op : ∀ f v, vecSq2C (mulVec2C (fun i j => U₀ f i j - V f i j) v) ≤
        δ ^ 2 * vecSq2C v := fun f v =>
      (vecSq2C_mulVec2C_le _ v).trans (mul_le_mul_of_nonneg_right (hΔ_sq f) (vecSq2C_nonneg _))
    have hΔ_opc : ∀ f v,
        vecSq2C (mulVec2C (conjMat2C (fun i j => U₀ f i j - V f i j)) v) ≤
          δ ^ 2 * vecSq2C v := fun f v => by
      refine (vecSq2C_mulVec2C_le _ v).trans (mul_le_mul_of_nonneg_right ?_ (vecSq2C_nonneg _))
      rw [frobSq2C_conjMat2C]; exact hΔ_sq f
    have hleg_u : ∀ f v, vecSq2C (mulVec2C (U₀ f) v) ≤ 1 * vecSq2C v := fun f v => by
      rw [vecSq2C_mulVec2C_unitary _ (hU₀ f), one_mul]
    have hleg_v : ∀ f v, vecSq2C (mulVec2C (V f) v) ≤ 1 * vecSq2C v := fun f v => by
      rw [vecSq2C_mulVec2C_unitary _ (hV f), one_mul]
    have hleg_uc : ∀ f v, vecSq2C (mulVec2C (conjMat2C (U₀ f)) v) ≤ 1 * vecSq2C v :=
      fun f v => by rw [vecSq2C_mulVec2C_unitary _ (isUnitary2C_conjMat2C (hU₀ f)), one_mul]
    have hleg_vc : ∀ f v, vecSq2C (mulVec2C (conjMat2C (V f)) v) ≤ 1 * vecSq2C v :=
      fun f v => by rw [vecSq2C_mulVec2C_unitary _ (isUnitary2C_conjMat2C (hV f)), one_mul]
    -- Four-step list-level telescope across legs 1, 2, 3, 4:
    let L₁ : WhitenedList n m₂ m₄ :=
      { b2 := fun k => ⟨(Y.b2 k).fPos, (Y.b2 k).fNeg,
          cMatMul (V (Y.b2 k).fPos) (cMatMul (Y.b2 k).val (adjoint2C (U₀ (Y.b2 k).fNeg)))⟩
        b4 := fun k => ⟨(Y.b4 k).f₁, (Y.b4 k).f₂, (Y.b4 k).g₁, (Y.b4 k).g₂,
          actBlock4 (V (Y.b4 k).f₁) (U₀ (Y.b4 k).f₂) (U₀ (Y.b4 k).g₁) (U₀ (Y.b4 k).g₂)
            (Y.b4 k).val⟩ }
    let L₂ : WhitenedList n m₂ m₄ :=
      { b2 := fun k => (unitaryAction V Y).b2 k
        b4 := fun k => ⟨(Y.b4 k).f₁, (Y.b4 k).f₂, (Y.b4 k).g₁, (Y.b4 k).g₂,
          actBlock4 (V (Y.b4 k).f₁) (V (Y.b4 k).f₂) (U₀ (Y.b4 k).g₁) (U₀ (Y.b4 k).g₂)
            (Y.b4 k).val⟩ }
    let L₃ : WhitenedList n m₂ m₄ :=
      { b2 := fun k => (unitaryAction V Y).b2 k
        b4 := fun k => ⟨(Y.b4 k).f₁, (Y.b4 k).f₂, (Y.b4 k).g₁, (Y.b4 k).g₂,
          actBlock4 (V (Y.b4 k).f₁) (V (Y.b4 k).f₂) (V (Y.b4 k).g₁) (U₀ (Y.b4 k).g₂)
            (Y.b4 k).val⟩ }
    have hstep1 : stackNorm (subList (unitaryAction U₀ Y) L₁) ≤ δ * stackNorm Y := by
      unfold stackNorm stackSqNorm
      rw [← Real.sqrt_sq hδ_nn, ← Real.sqrt_mul (sq_nonneg δ)]
      apply Real.sqrt_le_sqrt
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      refine add_le_add (Finset.sum_le_sum (fun m _ => ?_)) (Finset.sum_le_sum (fun m _ => ?_))
      · have hrew : (fun i j => ((unitaryAction U₀ Y).b2 m).val i j - (L₁.b2 m).val i j) =
            cMatMul (fun i j => U₀ (Y.b2 m).fPos i j - V (Y.b2 m).fPos i j)
              (cMatMul (Y.b2 m).val (adjoint2C (U₀ (Y.b2 m).fNeg))) := by
          funext i j; unfold unitaryAction L₁ cMatMul
          simp only [Fin.sum_univ_two, Fin.isValue]; ring
        dsimp only [subList]
        rw [hrew]
        calc
          frobSq2C (cMatMul _ (cMatMul (Y.b2 m).val (adjoint2C (U₀ (Y.b2 m).fNeg))))
              ≤ frobSq2C (fun i j => U₀ (Y.b2 m).fPos i j - V (Y.b2 m).fPos i j) *
                  frobSq2C (cMatMul (Y.b2 m).val (adjoint2C (U₀ (Y.b2 m).fNeg))) :=
                frobSq2C_cMatMul_le _ _
          _ ≤ δ ^ 2 * frobSq2C (Y.b2 m).val := by
                rw [frobSq2C_cMatMul_unitary_right _ _ (isUnitary2C_adjoint2C (hU₀ _))]
                exact mul_le_mul_of_nonneg_right (hΔ_sq _) (frobSq2C_nonneg _)
      · have hrew : (fun i₁ i₂ j₁ j₂ => ((unitaryAction U₀ Y).b4 m).val i₁ i₂ j₁ j₂ -
            (L₁.b4 m).val i₁ i₂ j₁ j₂) =
            actLeg1 (fun i j => U₀ (Y.b4 m).f₁ i j - V (Y.b4 m).f₁ i j)
              (actLeg2 (U₀ (Y.b4 m).f₂) (actLeg3Conj (U₀ (Y.b4 m).g₁)
                (actLeg4Conj (U₀ (Y.b4 m).g₂) (Y.b4 m).val))) := by
          funext i₁ i₂ j₁ j₂; unfold unitaryAction L₁ actBlock4 actLeg1
          simp only [Fin.sum_univ_two, Fin.isValue]; ring
        dsimp only [subList]
        rw [hrew]
        calc
          frobSq4 (actLeg1 _ _) ≤ δ ^ 2 * frobSq4 (actLeg2 (U₀ (Y.b4 m).f₂)
              (actLeg3Conj (U₀ (Y.b4 m).g₁) (actLeg4Conj (U₀ (Y.b4 m).g₂) (Y.b4 m).val))) :=
            frobSq4_actLeg1_le _ _ (hΔ_op _) _
          _ = δ ^ 2 * frobSq4 (Y.b4 m).val := by
              rw [frobSq4_actLeg2 _ (hU₀ _), frobSq4_actLeg3Conj _ (hU₀ _),
                frobSq4_actLeg4Conj _ (hU₀ _)]
    have hstep2 : stackNorm (subList L₁ L₂) ≤ δ * stackNorm Y := by
      unfold stackNorm stackSqNorm
      rw [← Real.sqrt_sq hδ_nn, ← Real.sqrt_mul (sq_nonneg δ)]
      apply Real.sqrt_le_sqrt
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      refine add_le_add (Finset.sum_le_sum (fun m _ => ?_)) (Finset.sum_le_sum (fun m _ => ?_))
      · have hrew : (fun i j => (L₁.b2 m).val i j - (L₂.b2 m).val i j) =
            cMatMul (cMatMul (V (Y.b2 m).fPos) (Y.b2 m).val)
              (adjoint2C (fun i j => U₀ (Y.b2 m).fNeg i j - V (Y.b2 m).fNeg i j)) := by
          funext i j; unfold L₁ L₂ unitaryAction cMatMul adjoint2C
          simp only [Fin.sum_univ_two, Fin.isValue, map_sub]; ring
        dsimp only [subList]
        rw [hrew]
        calc
          frobSq2C (cMatMul (cMatMul (V (Y.b2 m).fPos) (Y.b2 m).val) (adjoint2C _))
              ≤ frobSq2C (cMatMul (V (Y.b2 m).fPos) (Y.b2 m).val) *
                  frobSq2C (adjoint2C (fun i j => U₀ (Y.b2 m).fNeg i j - V (Y.b2 m).fNeg i j)) :=
                frobSq2C_cMatMul_le _ _
          _ ≤ frobSq2C (Y.b2 m).val * δ ^ 2 := by
                rw [frobSq2C_cMatMul_unitary_left _ _ (hV _), frobSq2C_adjoint2C]
                exact mul_le_mul_of_nonneg_left (hΔ_sq _) (frobSq2C_nonneg _)
          _ = δ ^ 2 * frobSq2C (Y.b2 m).val := by ring
      · have hrew : (fun i₁ i₂ j₁ j₂ => (L₁.b4 m).val i₁ i₂ j₁ j₂ -
            (L₂.b4 m).val i₁ i₂ j₁ j₂) =
            actLeg1 (V (Y.b4 m).f₁) (actLeg2 (fun i j => U₀ (Y.b4 m).f₂ i j - V (Y.b4 m).f₂ i j)
              (actLeg3Conj (U₀ (Y.b4 m).g₁) (actLeg4Conj (U₀ (Y.b4 m).g₂) (Y.b4 m).val))) := by
          funext i₁ i₂ j₁ j₂; unfold L₁ L₂ actBlock4 actLeg1 actLeg2
          simp only [Fin.sum_univ_two, Fin.isValue]; ring
        dsimp only [subList]
        rw [hrew, frobSq4_actLeg1 _ (hV _)]
        calc
          frobSq4 (actLeg2 _ _) ≤ δ ^ 2 * frobSq4 (actLeg3Conj (U₀ (Y.b4 m).g₁)
              (actLeg4Conj (U₀ (Y.b4 m).g₂) (Y.b4 m).val)) :=
            frobSq4_actLeg2_le _ _ (hΔ_op _) _
          _ = δ ^ 2 * frobSq4 (Y.b4 m).val := by
              rw [frobSq4_actLeg3Conj _ (hU₀ _), frobSq4_actLeg4Conj _ (hU₀ _)]
    have hstep3 : stackNorm (subList L₂ L₃) ≤ δ * stackNorm Y := by
      unfold stackNorm stackSqNorm
      rw [← Real.sqrt_sq hδ_nn, ← Real.sqrt_mul (sq_nonneg δ)]
      apply Real.sqrt_le_sqrt
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      refine add_le_add (Finset.sum_le_sum (fun m _ => ?_)) (Finset.sum_le_sum (fun m _ => ?_))
      · dsimp only [subList, L₂, L₃]
        have hzero : (fun i j => ((unitaryAction V Y).b2 m).val i j -
            ((unitaryAction V Y).b2 m).val i j) = fun _ _ => 0 := by funext i j; ring
        rw [hzero]
        unfold frobSq2C; simp only [Complex.normSq_zero, add_zero]
        exact mul_nonneg (sq_nonneg δ) (frobSq2C_nonneg _)
      · have hrew : (fun i₁ i₂ j₁ j₂ => (L₂.b4 m).val i₁ i₂ j₁ j₂ -
            (L₃.b4 m).val i₁ i₂ j₁ j₂) =
            actLeg1 (V (Y.b4 m).f₁) (actLeg2 (V (Y.b4 m).f₂)
              (actLeg3Conj (fun i j => U₀ (Y.b4 m).g₁ i j - V (Y.b4 m).g₁ i j)
                (actLeg4Conj (U₀ (Y.b4 m).g₂) (Y.b4 m).val))) := by
          funext i₁ i₂ j₁ j₂; unfold L₂ L₃ actBlock4 actLeg1 actLeg2 actLeg3Conj
          simp only [Fin.sum_univ_two, Fin.isValue, map_sub]; ring
        dsimp only [subList]
        rw [hrew, frobSq4_actLeg1 _ (hV _), frobSq4_actLeg2 _ (hV _)]
        calc
          frobSq4 (actLeg3Conj _ _) ≤ δ ^ 2 * frobSq4 (actLeg4Conj (U₀ (Y.b4 m).g₂) (Y.b4 m).val) :=
            frobSq4_actLeg3Conj_le _ _ (hΔ_opc _) _
          _ = δ ^ 2 * frobSq4 (Y.b4 m).val := by rw [frobSq4_actLeg4Conj _ (hU₀ _)]
    have hstep4 : stackNorm (subList L₃ (unitaryAction V Y)) ≤ δ * stackNorm Y := by
      unfold stackNorm stackSqNorm
      rw [← Real.sqrt_sq hδ_nn, ← Real.sqrt_mul (sq_nonneg δ)]
      apply Real.sqrt_le_sqrt
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      refine add_le_add (Finset.sum_le_sum (fun m _ => ?_)) (Finset.sum_le_sum (fun m _ => ?_))
      · dsimp only [subList, L₃]
        have hzero : (fun i j => ((unitaryAction V Y).b2 m).val i j -
            ((unitaryAction V Y).b2 m).val i j) = fun _ _ => 0 := by funext i j; ring
        rw [hzero]
        unfold frobSq2C; simp only [Complex.normSq_zero, add_zero]
        exact mul_nonneg (sq_nonneg δ) (frobSq2C_nonneg _)
      · have hrew : (fun i₁ i₂ j₁ j₂ => (L₃.b4 m).val i₁ i₂ j₁ j₂ -
            ((unitaryAction V Y).b4 m).val i₁ i₂ j₁ j₂) =
            actLeg1 (V (Y.b4 m).f₁) (actLeg2 (V (Y.b4 m).f₂) (actLeg3Conj (V (Y.b4 m).g₁)
              (actLeg4Conj (fun i j => U₀ (Y.b4 m).g₂ i j - V (Y.b4 m).g₂ i j)
                (Y.b4 m).val))) := by
          funext i₁ i₂ j₁ j₂; unfold L₃ unitaryAction actBlock4 actLeg1 actLeg2 actLeg3Conj
            actLeg4Conj
          simp only [Fin.sum_univ_two, Fin.isValue, map_sub]; ring
        dsimp only [subList]
        rw [hrew, frobSq4_actLeg1 _ (hV _), frobSq4_actLeg2 _ (hV _),
          frobSq4_actLeg3Conj _ (hV _)]
        exact frobSq4_actLeg4Conj_le _ _ (hΔ_opc _) _
    have ht12 := subList_add_cancel (unitaryAction U₀ Y) L₁ L₂
    have ht123 := subList_add_cancel (unitaryAction U₀ Y) L₂ L₃
    have ht1234 := subList_add_cancel (unitaryAction U₀ Y) L₃ (unitaryAction V Y)
    have h4 : 4 * δ = 20 * Real.pi / (k : ℝ) := by unfold δ; ring
    have h4' : 4 * (δ * stackNorm Y) = (20 * Real.pi / (k : ℝ)) * stackNorm Y := by
      rw [← mul_assoc, h4]
    linarith
  rw [hd_eq]
  linarith

/-- **Claim H8 (Cauchy Limit Non-Realizable Counterexample)**:
Let `Z_f = G` (standard proper complex Gaussian) and `Z_g = ((G₁ + R_ε)/√(1+ε), G₂)ᵀ` with
independent circular `R_ε` having `|R_ε| = 1/√ε` with probability `ε²` (`0 < ε < 1`).
Their powers equal `I`, their cross block `(1/√(1+ε)) I → I`, and their first-coordinate self
fourth cumulants are `0` and `(1 - 2 ε²)/(1 + ε)² → 1`. Any realizable limiting random pair
with powers `I, I` and cross block `I` satisfies `E[|Z_f1 - Z_g1|²] = 0`, forcing matching
fourth moments and contradicting `0 ≠ 1`. -/
theorem h8_cauchy_limit_nonrealizable_witness :
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      -- Second moment of `R_ε` is `ε`, fourth moment is `1`, so `Var((G₁ + R_ε)/√(1+ε)) = 1`:
      (ε ^ 2 * (1 / Real.sqrt ε) ^ 2 = ε) ∧
      ((1 + ε) / (1 + ε) = 1) ∧
      -- First-coordinate self fourth cumulant of `(G₁ + R_ε)/√(1+ε)`:
      ((ε ^ 2 * (1 / Real.sqrt ε) ^ 4 - 2 * (ε ^ 2 * (1 / Real.sqrt ε) ^ 2) ^ 2) /
        (1 + ε) ^ 2 = (1 - 2 * ε ^ 2) / (1 + ε) ^ 2)) ∧
    -- No limiting probability space functional `E` can match powers `I`, cross block `I`,
    -- and distinct fourth cumulants `0 ≠ 1`:
    (∀ (E_norm2_f E_norm2_g E_cross_re E_sqdiff c4_f c4_g : ℝ),
      E_norm2_f = 1 → E_norm2_g = 1 → E_cross_re = 1 →
      E_sqdiff = E_norm2_f + E_norm2_g - 2 * E_cross_re →
      (E_sqdiff = 0 → c4_f = c4_g) → c4_f = 0 → c4_g = 1 → False) := by
  refine ⟨?_, ?_⟩
  · intro ε hε0 _
    have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε0.le
    refine ⟨?_, ?_, ?_⟩
    · rw [div_pow, one_pow, hsq]; field_simp [hε0.ne']
    · exact div_self (by linarith)
    · have h4 : (1 / Real.sqrt ε) ^ 4 = 1 / ε ^ 2 := by
        calc
          (1 / Real.sqrt ε) ^ 4 = 1 / (Real.sqrt ε ^ 2) ^ 2 := by ring
          _ = 1 / ε ^ 2 := by rw [hsq]
      rw [h4, div_pow, one_pow, hsq]
      field_simp [hε0.ne', (by linarith : 1 + ε ≠ 0)]
  · intro Ef Eg Ec Ed c4f c4g hf hg hc hdiff himp hc4f hc4g
    have hd0 : Ed = 0 := by rw [hdiff, hf, hg, hc]; norm_num
    have heq := himp hd0
    linarith

end ClaimH8
/-! ## Section 4: Claim I14 — Closure Test, Path Approximation & Positive-Margin Obstructions -/

section ClaimI14

/-- Traceless complex 2x2 matrix `(p, b; c, -p)` parameterized by `(p, b, c) : ℂ³`. -/
structure Traceless2C where
  p : ℂ
  b : ℂ
  c : ℂ

/-- Matrix realization of a `Traceless2C`. -/
def Traceless2C.toMat (T : Traceless2C) : Fin 2 → Fin 2 → ℂ :=
  mat2C T.p T.b T.c (-T.p)

/-- Quadratic invariant `q(T) = -det(T) = p^2 + b * c`. -/
def Traceless2C.q (T : Traceless2C) : ℂ :=
  T.p ^ 2 + T.b * T.c

/-- Squared Frobenius norm `‖T‖_F^2 = 2 |p|^2 + |b|^2 + |c|^2` of a `Traceless2C`. -/
def Traceless2C.frobSq (T : Traceless2C) : ℝ :=
  2 * Complex.normSq T.p + Complex.normSq T.b + Complex.normSq T.c

/-- Frobenius norm `‖T‖_F` of a `Traceless2C`. -/
noncomputable def Traceless2C.frobNorm (T : Traceless2C) : ℝ :=
  Real.sqrt T.frobSq

lemma Traceless2C.frobSq_eq_frobSq2C (T : Traceless2C) :
    T.frobSq = frobSq2C T.toMat := by
  unfold Traceless2C.frobSq frobSq2C Traceless2C.toMat mat2C
  rw [Complex.normSq_neg]
  ring

lemma Traceless2C.frobSq_nonneg (T : Traceless2C) : 0 ≤ T.frobSq := by
  rw [T.frobSq_eq_frobSq2C]; exact frobSq2C_nonneg _

lemma Traceless2C.one_le_frobSq_of_q_eq_one (T : Traceless2C) (hq : T.q = 1) :
    1 ≤ T.frobSq := by
  have hre : Complex.normSq T.p + ‖T.b‖ * ‖T.c‖ ≥ 1 := by
    have hnorm : ‖T.q‖ = 1 := by rw [hq, norm_one]
    unfold Traceless2C.q at hnorm
    have htri : ‖T.p ^ 2 + T.b * T.c‖ ≤ ‖T.p‖ ^ 2 + ‖T.b‖ * ‖T.c‖ :=
      (norm_add_le _ _).trans (by rw [norm_pow, norm_mul])
    rw [hnorm, Complex.sq_norm] at htri
    exact htri
  have hbc : 2 * (‖T.b‖ * ‖T.c‖) ≤ ‖T.b‖ ^ 2 + ‖T.c‖ ^ 2 := by
    nlinarith [sq_nonneg (‖T.b‖ - ‖T.c‖)]
  rw [Complex.sq_norm, Complex.sq_norm] at hbc
  unfold Traceless2C.frobSq
  linarith [Complex.normSq_nonneg T.p]

/-- Apply a 2x2 matrix to a single slot `j : Fin 4` of a 4-tensor (with conjugation on negative
slots `j = 2, 3`). -/
def actBlock4Slot (j : Fin 4) (M : Fin 2 → Fin 2 → ℂ)
    (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ :=
  match j with
  | 0 => actLeg1 M T
  | 1 => actLeg2 M T
  | 2 => actLeg3Conj M T
  | 3 => actLeg4Conj M T

/-- Vertex index at slot `j : Fin 4` of a `Block4 n`. -/
def Block4.slotVertex {n : ℕ} (bk : Block4 n) : Fin 4 → Fin n
  | 0 => bk.f₁
  | 1 => bk.f₂
  | 2 => bk.g₁
  | 3 => bk.g₂

/-- Squared Frobenius norm of all active-slot differences `A_S(X) T` (Equation 68), keeping
all comparisons including same-sign pairs in 4th-order blocks and self-loops. -/
def activeResidualSq {n m₂ m₄ : ℕ} (S : Fin n → Prop) [DecidablePred S]
    (X : WhitenedList n m₂ m₄) (T : Fin n → Traceless2C) : ℝ :=
  (∑ k : Fin m₂, if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then
    frobSq2C (fun i j => cMatMul (T (X.b2 k).fPos).toMat (X.b2 k).val i j -
      cMatMul (X.b2 k).val (adjoint2C (T (X.b2 k).fNeg).toMat) i j) else 0) +
  (∑ k : Fin m₄, ∑ j₁ : Fin 4, ∑ j₂ : Fin 4,
    if j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂) then
      frobSq4 (fun i₁ i₂ p₁ p₂ =>
        actBlock4Slot j₁ (T ((X.b4 k).slotVertex j₁)).toMat (X.b4 k).val i₁ i₂ p₁ p₂ -
        actBlock4Slot j₂ (T ((X.b4 k).slotVertex j₂)).toMat (X.b4 k).val i₁ i₂ p₁ p₂)
    else 0)

/-- Kernel `K_S = ker A_S(X)` of the signed active-slot operator (Equation 68). -/
def InKerA {n m₂ m₄ : ℕ} (S : Fin n → Prop) (X : WhitenedList n m₂ m₄)
    (T : Fin n → Traceless2C) : Prop :=
  (∀ k : Fin m₂, S (X.b2 k).fPos → S (X.b2 k).fNeg →
    cMatMul (T (X.b2 k).fPos).toMat (X.b2 k).val =
      cMatMul (X.b2 k).val (adjoint2C (T (X.b2 k).fNeg).toMat)) ∧
  (∀ k : Fin m₄, ∀ j₁ j₂ : Fin 4, j₁ < j₂ →
    S ((X.b4 k).slotVertex j₁) → S ((X.b4 k).slotVertex j₂) →
    actBlock4Slot j₁ (T ((X.b4 k).slotVertex j₁)).toMat (X.b4 k).val =
      actBlock4Slot j₂ (T ((X.b4 k).slotVertex j₂)).toMat (X.b4 k).val)

/-- Normalized compatible tuple on vertex subset `S`. -/
def IsCompatibleS {n m₂ m₄ : ℕ} (S : Fin n → Prop) (X : WhitenedList n m₂ m₄)
    (T : Fin n → Traceless2C) : Prop :=
  InKerA S X T ∧ ∀ f, S f → (T f).q = 1

/-- Nilpotent tuple on vertex subset `S` (`q(N_f) = 0`). -/
def IsNilpotentS {n m₂ m₄ : ℕ} (S : Fin n → Prop) (X : WhitenedList n m₂ m₄)
    (N : Fin n → Traceless2C) : Prop :=
  InKerA S X N ∧ ∀ f, S f → (N f).q = 0

lemma activeResidualSq_eq_zero_iff {n m₂ m₄ : ℕ} (S : Fin n → Prop) [DecidablePred S]
    (X : WhitenedList n m₂ m₄) (T : Fin n → Traceless2C) :
    activeResidualSq S X T = 0 ↔ InKerA S X T := by
  have hf4_nn : ∀ Z : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ, 0 ≤ frobSq4 Z := fun Z => by
    unfold frobSq4
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))))
  have h2_nn : ∀ k : Fin m₂, 0 ≤ (if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then
      frobSq2C (fun i j => cMatMul (T (X.b2 k).fPos).toMat (X.b2 k).val i j -
        cMatMul (X.b2 k).val (adjoint2C (T (X.b2 k).fNeg).toMat) i j) else 0) := by
    intro k
    let term2 := frobSq2C (fun i j => cMatMul (T (X.b2 k).fPos).toMat (X.b2 k).val i j -
      cMatMul (X.b2 k).val (adjoint2C (T (X.b2 k).fNeg).toMat) i j)
    by_cases h : S (X.b2 k).fPos ∧ S (X.b2 k).fNeg
    · have hite : (if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then term2 else (0 : ℝ)) = term2 := by
        simp [h]
      change 0 ≤ (if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then term2 else (0 : ℝ))
      rw [hite]; exact frobSq2C_nonneg _
    · have hite : (if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then term2 else (0 : ℝ)) = 0 := by
        simp [h]
      change 0 ≤ (if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then term2 else (0 : ℝ))
      rw [hite]
  have h4_nn : ∀ k j₁ j₂, 0 ≤ (if j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧
      S ((X.b4 k).slotVertex j₂) then
      frobSq4 (fun i₁ i₂ p₁ p₂ =>
        actBlock4Slot j₁ (T ((X.b4 k).slotVertex j₁)).toMat (X.b4 k).val i₁ i₂ p₁ p₂ -
        actBlock4Slot j₂ (T ((X.b4 k).slotVertex j₂)).toMat (X.b4 k).val i₁ i₂ p₁ p₂)
      else 0) := by
    intro k j₁ j₂
    split_ifs
    · exact hf4_nn _
    · exact le_refl 0
  constructor
  · intro h0
    unfold activeResidualSq at h0
    have s2_nn := Finset.sum_nonneg (s := Finset.univ) (fun k _ => h2_nn k)
    have s4_nn : 0 ≤ ∑ k : Fin m₄, ∑ j₁ : Fin 4, ∑ j₂ : Fin 4,
        if j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂) then
          frobSq4 (fun i₁ i₂ p₁ p₂ =>
            actBlock4Slot j₁ (T ((X.b4 k).slotVertex j₁)).toMat (X.b4 k).val i₁ i₂ p₁ p₂ -
            actBlock4Slot j₂ (T ((X.b4 k).slotVertex j₂)).toMat (X.b4 k).val i₁ i₂ p₁ p₂)
        else 0 :=
      Finset.sum_nonneg (s := Finset.univ) (fun k _ =>
        Finset.sum_nonneg (s := Finset.univ) (fun j₁ _ =>
          Finset.sum_nonneg (s := Finset.univ) (fun j₂ _ => h4_nn k j₁ j₂)))
    have hz2 : (∑ k : Fin m₂, if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then
        frobSq2C (fun i j => cMatMul (T (X.b2 k).fPos).toMat (X.b2 k).val i j -
          cMatMul (X.b2 k).val (adjoint2C (T (X.b2 k).fNeg).toMat) i j) else 0) = 0 := by
      linarith
    have hz4 : (∑ k : Fin m₄, ∑ j₁ : Fin 4, ∑ j₂ : Fin 4,
        if j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂) then
          frobSq4 (fun i₁ i₂ p₁ p₂ =>
            actBlock4Slot j₁ (T ((X.b4 k).slotVertex j₁)).toMat (X.b4 k).val i₁ i₂ p₁ p₂ -
            actBlock4Slot j₂ (T ((X.b4 k).slotVertex j₂)).toMat (X.b4 k).val i₁ i₂ p₁ p₂)
        else 0) = 0 := by
      linarith
    have h2e := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => h2_nn k)).mp hz2
    have h4e := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun j₂ _ => h4_nn k _ j₂)))).mp hz4
    refine ⟨?_, ?_⟩
    · intro k hp hn
      have hk := h2e k (Finset.mem_univ k)
      have hite : (if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then
          frobSq2C (fun i j => cMatMul (T (X.b2 k).fPos).toMat (X.b2 k).val i j -
            cMatMul (X.b2 k).val (adjoint2C (T (X.b2 k).fNeg).toMat) i j) else 0) =
          frobSq2C (fun i j => cMatMul (T (X.b2 k).fPos).toMat (X.b2 k).val i j -
            cMatMul (X.b2 k).val (adjoint2C (T (X.b2 k).fNeg).toMat) i j) := by simp [hp, hn]
      rw [hite] at hk
      unfold frobSq2C at hk
      simp only [Fin.isValue] at hk
      funext i j
      have hij : Complex.normSq (cMatMul (T (X.b2 k).fPos).toMat (X.b2 k).val i j -
          cMatMul (X.b2 k).val (adjoint2C (T (X.b2 k).fNeg).toMat) i j) = 0 := by
        rcases fin2_eq_zero_or_one i with rfl | rfl <;>
          rcases fin2_eq_zero_or_one j with rfl | rfl <;>
          linarith [Complex.normSq_nonneg (cMatMul (T (X.b2 k).fPos).toMat (X.b2 k).val 0 0 -
              cMatMul (X.b2 k).val (adjoint2C (T (X.b2 k).fNeg).toMat) 0 0),
            Complex.normSq_nonneg (cMatMul (T (X.b2 k).fPos).toMat (X.b2 k).val 0 1 -
              cMatMul (X.b2 k).val (adjoint2C (T (X.b2 k).fNeg).toMat) 0 1),
            Complex.normSq_nonneg (cMatMul (T (X.b2 k).fPos).toMat (X.b2 k).val 1 0 -
              cMatMul (X.b2 k).val (adjoint2C (T (X.b2 k).fNeg).toMat) 1 0),
            Complex.normSq_nonneg (cMatMul (T (X.b2 k).fPos).toMat (X.b2 k).val 1 1 -
              cMatMul (X.b2 k).val (adjoint2C (T (X.b2 k).fNeg).toMat) 1 1)]
      exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hij)
    · intro k j₁ j₂ hj h1 h2
      have hk1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => h4_nn k _ _))).mp (h4e k (Finset.mem_univ k))
        j₁ (Finset.mem_univ j₁)
      have hk2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        h4_nn k j₁ _)).mp hk1 j₂ (Finset.mem_univ j₂)
      have hite : (if j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂) then
          frobSq4 (fun i₁ i₂ p₁ p₂ =>
            actBlock4Slot j₁ (T ((X.b4 k).slotVertex j₁)).toMat (X.b4 k).val i₁ i₂ p₁ p₂ -
            actBlock4Slot j₂ (T ((X.b4 k).slotVertex j₂)).toMat (X.b4 k).val i₁ i₂ p₁ p₂)
          else 0) = frobSq4 (fun i₁ i₂ p₁ p₂ =>
            actBlock4Slot j₁ (T ((X.b4 k).slotVertex j₁)).toMat (X.b4 k).val i₁ i₂ p₁ p₂ -
            actBlock4Slot j₂ (T ((X.b4 k).slotVertex j₂)).toMat (X.b4 k).val i₁ i₂ p₁ p₂) := by
        simp [hj, h1, h2]
      rw [hite] at hk2
      unfold frobSq4 at hk2
      have he1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
          Complex.normSq_nonneg _))))).mp hk2
      funext i₁ i₂ p₁ p₂
      have he2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)))).mp
        (he1 i₁ (Finset.mem_univ i₁)) i₂ (Finset.mem_univ i₂)
      have he3 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        Complex.normSq_nonneg _))).mp he2 p₁ (Finset.mem_univ p₁)
      have he4 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Complex.normSq_nonneg _)).mp he3 p₂ (Finset.mem_univ p₂)
      exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp he4)
  · rintro ⟨hk2, hk4⟩
    unfold activeResidualSq
    have h2 : ∑ k : Fin m₂, (if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then
        frobSq2C (fun i j => cMatMul (T (X.b2 k).fPos).toMat (X.b2 k).val i j -
          cMatMul (X.b2 k).val (adjoint2C (T (X.b2 k).fNeg).toMat) i j) else 0) = 0 := by
      refine Finset.sum_eq_zero (fun k _ => ?_)
      split_ifs with h
      · rw [hk2 k h.1 h.2]
        unfold frobSq2C; simp only [sub_self, Complex.normSq_zero, add_zero]
      · rfl
    have h4 : ∑ k : Fin m₄, ∑ j₁ : Fin 4, ∑ j₂ : Fin 4,
        (if j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂) then
          frobSq4 (fun i₁ i₂ p₁ p₂ =>
            actBlock4Slot j₁ (T ((X.b4 k).slotVertex j₁)).toMat (X.b4 k).val i₁ i₂ p₁ p₂ -
            actBlock4Slot j₂ (T ((X.b4 k).slotVertex j₂)).toMat (X.b4 k).val i₁ i₂ p₁ p₂)
          else 0) = 0 := by
      refine Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun j₁ _ =>
        Finset.sum_eq_zero (fun j₂ _ => ?_)))
      split_ifs with h
      · rw [hk4 k j₁ j₂ h.1 h.2.1 h.2.2]
        unfold frobSq4; simp only [sub_self, Complex.normSq_zero, Finset.sum_const_zero]
      · rfl
    rw [h2, h4, add_zero]

/-- **Claim I14 (Equation 69, Nonnegative Quadratic Zero-Set Linearity & Simultaneous Nilpotent
Witness)**:
1. If a symmetric bilinear form `B : V → V → ℝ` satisfies `0 ≤ B v v` for all `v`, then its zero
   set `{v | B v v = 0}` coincides with the linear kernel `{v | ∀ w, B v w = 0}`, hence is
   closed under addition and scalar multiplication.
2. Consequently, on any finite list of vertices where each vertex `f` admits some nilpotent tuple
   `N_f` in a real-linear subspace `K` with `N_f(f) ≠ 0`, there exists a single simultaneous
   nilpotent tuple `N ∈ K` that is nonzero at every vertex of the list. -/
theorem i14_nonneg_quadratic_zero_set_linear {d : ℕ} (B : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (hadd : ∀ u v w, B (fun i => u i + v i) w = B u w + B v w)
    (hsmul : ∀ t : ℝ, ∀ v w, B (fun i => t * v i) w = t * B v w)
    (hsymm : ∀ v w, B v w = B w v)
    (hnn : ∀ v, 0 ≤ B v v) :
    (∀ v, B v v = 0 ↔ ∀ w, B v w = 0) ∧
    (∀ u v, B u u = 0 → B v v = 0 → B (fun i => u i + v i) (fun i => u i + v i) = 0) ∧
    (∀ (n : ℕ) (K : (Fin n → Traceless2C) → Prop),
      K (fun _ => ⟨0, 0, 0⟩) →
      (∀ N₁ N₂, K N₁ → K N₂ → K (fun f => ⟨(N₁ f).p + (N₂ f).p,
        (N₁ f).b + (N₂ f).b, (N₁ f).c + (N₂ f).c⟩)) →
      (∀ c : ℝ, ∀ N, K N → K (fun f => ⟨(c : ℂ) * (N f).p,
        (c : ℂ) * (N f).b, (c : ℂ) * (N f).c⟩)) →
      ∀ l : List (Fin n),
        (∀ f ∈ l, ∃ N, K N ∧ N f ≠ ⟨0, 0, 0⟩) →
        ∃ N, K N ∧ ∀ f ∈ l, N f ≠ ⟨0, 0, 0⟩) := by
  have hchar : ∀ v, B v v = 0 ↔ ∀ w, B v w = 0 := by
    intro v
    constructor
    · intro hv0 w
      by_contra hvw
      let t : ℝ := -B v w / (B w w + 1)
      have hden_pos : 0 < B w w + 1 := by linarith [hnn w]
      have hexp : B (fun i => v i + t * w i) (fun i => v i + t * w i) =
          B v v + 2 * t * B v w + t ^ 2 * B w w := by
        have hR : ∀ u, B u (fun i => v i + t * w i) = B u v + t * B u w := fun u => by
          rw [hsymm, hadd, hsymm v u, hsmul, hsymm w u]
        rw [hadd, hR v, hsmul, hR w, hsymm w v]
        ring
      have hpos := hnn (fun i => v i + t * w i)
      rw [hexp, hv0, zero_add] at hpos
      have hnum_neg : 2 * t * B v w + t ^ 2 * B w w < 0 := by
        unfold t
        have hrew : 2 * (-B v w / (B w w + 1)) * B v w +
            (-B v w / (B w w + 1)) ^ 2 * B w w =
            -(B v w) ^ 2 * (B w w + 2) / (B w w + 1) ^ 2 := by
          field_simp [hden_pos.ne']; ring
        rw [hrew]
        have hsq : 0 < (B v w) ^ 2 := sq_pos_of_ne_zero hvw
        have h2 : 0 < B w w + 2 := by linarith [hnn w]
        exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos hden_pos)
      linarith
    · intro hw; exact hw v
  refine ⟨hchar, ?_, ?_⟩
  · intro u v hu hv
    rw [hchar] at hu hv ⊢
    intro w; rw [hadd, hu w, hv w, add_zero]
  · intro n K Kzero Kadd Ksmul l
    induction l with
    | nil =>
        intro _
        exact ⟨fun _ => ⟨0, 0, 0⟩, Kzero, fun _ h => by simp only [List.not_mem_nil] at h⟩
    | cons f₀ rest ih =>
        intro hmem
        obtain ⟨N₀, hKN₀, hN₀_nz⟩ := ih (fun f hf => hmem f (by simp only [List.mem_cons, hf,
          or_true]))
        obtain ⟨Nf, hKNf, hNf_nz⟩ := hmem f₀ (by simp only [List.mem_cons, true_or])
        let addT : (Fin n → Traceless2C) → (Fin n → Traceless2C) → Fin n → Traceless2C :=
          fun A B g => ⟨(A g).p + (B g).p, (A g).b + (B g).b, (A g).c + (B g).c⟩
        let smulT : ℝ → (Fin n → Traceless2C) → Fin n → Traceless2C :=
          fun c A g => ⟨(c : ℂ) * (A g).p, (c : ℂ) * (A g).b, (c : ℂ) * (A g).c⟩
        -- Choose an integer `k ∈ {0, ..., rest.length + 1}` avoiding at most `rest.length + 1`
        -- bad scalars `(one per element of `f₀ :: rest`).
        have hex_k : ∃ k : Fin (rest.length + 2),
            ∀ g ∈ f₀ :: rest, addT N₀ (smulT (k : ℝ) Nf) g ≠ ⟨0, 0, 0⟩ := by
          by_contra hbad
          push Not at hbad
          have hchoose : ∀ k : Fin (rest.length + 2),
              ∃ g ∈ f₀ :: rest, addT N₀ (smulT (k : ℝ) Nf) g = ⟨0, 0, 0⟩ := hbad
          choose gfun hgmem hg0 using hchoose
          let idxMap : Fin (rest.length + 2) → Fin (rest.length + 1) := fun k =>
            ⟨(f₀ :: rest).idxOf (gfun k), by
              have hlt := List.idxOf_lt_length_of_mem (hgmem k)
              simpa only [List.length_cons] using hlt⟩
          have hinj : Function.Injective idxMap := by
            intro k₁ k₂ hik
            have hidx_eq : (f₀ :: rest).idxOf (gfun k₁) = (f₀ :: rest).idxOf (gfun k₂) :=
              congrArg Fin.val hik
            have hg_eq : gfun k₁ = gfun k₂ := by
              have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hgmem k₁))
              have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hgmem k₂))
              rw [← h1, ← h2]
              congr 1
            have heq1 := hg0 k₁
            have heq2 := hg0 k₂
            rw [hg_eq] at heq1
            let g := gfun k₂
            have hp : ((k₁ : ℂ) - (k₂ : ℂ)) * (Nf g).p = 0 := by
              have e1 := congrArg Traceless2C.p heq1
              have e2 := congrArg Traceless2C.p heq2
              unfold addT smulT at e1 e2
              dsimp only at e1 e2
              linear_combination e1 - e2
            have hb : ((k₁ : ℂ) - (k₂ : ℂ)) * (Nf g).b = 0 := by
              have e1 := congrArg Traceless2C.b heq1
              have e2 := congrArg Traceless2C.b heq2
              unfold addT smulT at e1 e2
              dsimp only at e1 e2
              linear_combination e1 - e2
            have hc : ((k₁ : ℂ) - (k₂ : ℂ)) * (Nf g).c = 0 := by
              have e1 := congrArg Traceless2C.c heq1
              have e2 := congrArg Traceless2C.c heq2
              unfold addT smulT at e1 e2
              dsimp only at e1 e2
              linear_combination e1 - e2
            by_cases hk12 : k₁ = k₂
            · exact hk12
            · have hdiff_ne : ((k₁ : ℂ) - (k₂ : ℂ)) ≠ 0 := by
                intro hz
                have heq_nat : (k₁ : ℕ) = (k₂ : ℕ) :=
                  Nat.cast_injective (sub_eq_zero.mp hz)
                exact hk12 (Fin.ext heq_nat)
              have hNfg0 : Nf g = ⟨0, 0, 0⟩ := by
                cases hng : Nf g with | mk p b c =>
                rw [hng] at hp hb hc
                dsimp only at hp hb hc
                rw [(mul_eq_zero.mp hp).resolve_left hdiff_ne,
                  (mul_eq_zero.mp hb).resolve_left hdiff_ne,
                  (mul_eq_zero.mp hc).resolve_left hdiff_ne]
              -- If `Nf g = 0`, then `N₀ g = 0` from `heq1`, impossible for `g ∈ rest` and `g = f₀`!
              have hN0g0 : N₀ g = ⟨0, 0, 0⟩ := by
                have e := heq2
                change addT N₀ (smulT (k₂ : ℝ) Nf) g = ⟨0, 0, 0⟩ at e
                unfold addT smulT at e
                rw [hNfg0] at e
                cases hn0 : N₀ g with | mk p₀ b₀ c₀ =>
                rw [hn0] at e
                dsimp only at e
                have ep := congrArg Traceless2C.p e
                have eb := congrArg Traceless2C.b e
                have ec := congrArg Traceless2C.c e
                dsimp only at ep eb ec
                simp only [mul_zero, add_zero] at ep eb ec
                rw [ep, eb, ec]
              rcases List.mem_cons.mp (hgmem k₂) with hgf | hgr
              · change g = f₀ at hgf
                rw [hgf] at hNfg0
                exact absurd hNfg0 hNf_nz
              · exact absurd hN0g0 (hN₀_nz g hgr)
          have hcard := Fintype.card_le_of_injective idxMap hinj
          simp only [Fintype.card_fin] at hcard
          omega
        obtain ⟨k, hk⟩ := hex_k
        exact ⟨addT N₀ (smulT (k : ℝ) Nf), Kadd N₀ _ hKN₀ (Ksmul _ Nf hKNf), hk⟩

lemma fin_sum_pair_sq_eq {m d : ℕ} (u : Fin m → Fin d → ℝ) :
    ∑ j : Fin m, ∑ k : Fin m, vecSqNorm (fun t => u j t - u k t) =
      2 * (m : ℝ) * (∑ j : Fin m, vecSqNorm (u j)) -
        2 * vecSqNorm (fun t => ∑ j : Fin m, u j t) := by
  have hexp : ∀ j k : Fin m, vecSqNorm (fun t => u j t - u k t) =
      vecSqNorm (u j) + vecSqNorm (u k) - 2 * dotProd (u j) (u k) := by
    intro j k
    unfold vecSqNorm dotProd
    have hmul : 2 * ∑ t : Fin d, u j t * u k t = ∑ t : Fin d, 2 * (u j t * u k t) :=
      Finset.mul_sum _ _ _
    rw [hmul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun t _ => by ring)
  have hsum_dp : ∑ j : Fin m, ∑ k : Fin m, dotProd (u j) (u k) =
      vecSqNorm (fun t => ∑ j : Fin m, u j t) := by
    unfold dotProd vecSqNorm
    calc
      ∑ j : Fin m, ∑ k : Fin m, ∑ t : Fin d, u j t * u k t
          = ∑ j : Fin m, ∑ t : Fin d, ∑ k : Fin m, u j t * u k t :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ t : Fin d, ∑ j : Fin m, ∑ k : Fin m, u j t * u k t := Finset.sum_comm
      _ = ∑ t : Fin d, (∑ j : Fin m, u j t) ^ 2 := by
            refine Finset.sum_congr rfl (fun t _ => ?_)
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
  calc
    ∑ j : Fin m, ∑ k : Fin m, vecSqNorm (fun t => u j t - u k t)
        = ∑ j : Fin m, ∑ k : Fin m, (vecSqNorm (u j) + vecSqNorm (u k) - 2 * dotProd (u j) (u k)) :=
          Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => hexp j k))
    _ = ∑ j : Fin m, (∑ k : Fin m, vecSqNorm (u j) + ∑ k : Fin m, vecSqNorm (u k) -
          2 * ∑ k : Fin m, dotProd (u j) (u k)) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ j : Fin m, (m : ℝ) * vecSqNorm (u j) + ∑ j : Fin m, (∑ k : Fin m, vecSqNorm (u k)) -
          2 * ∑ j : Fin m, ∑ k : Fin m, dotProd (u j) (u k) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ = 2 * (m : ℝ) * (∑ j : Fin m, vecSqNorm (u j)) -
          2 * vecSqNorm (fun t => ∑ j : Fin m, u j t) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_dp]
          ring

/-- **Claim I14 (Equation 73, Active-Slot Perturbation Bound)**:
For any block perturbation `E = X - Y` (`‖E‖_stack ≤ δ`) and any tuple `T` solving `InKerA S Y T`,
every pair comparison `j < k` on active slots satisfies `‖A_S(X) T‖² ≤ 16 * δ² * M²`, where
`M² = max_{f ∈ S} ‖T_f‖_F²` (or any upper bound on `‖T_f‖_F²` over `S`), including repeated
vertices and same-sign slot pairs. -/
theorem i14_active_slot_perturbation_bound {n m₂ m₄ : ℕ}
    (S : Fin n → Prop) [DecidablePred S] (X Y : WhitenedList n m₂ m₄)
    (hXY2 : ∀ k, (X.b2 k).fPos = (Y.b2 k).fPos ∧ (X.b2 k).fNeg = (Y.b2 k).fNeg)
    (hXY4 : ∀ k, (X.b4 k).f₁ = (Y.b4 k).f₁ ∧ (X.b4 k).f₂ = (Y.b4 k).f₂ ∧
      (X.b4 k).g₁ = (Y.b4 k).g₁ ∧ (X.b4 k).g₂ = (Y.b4 k).g₂)
    (T : Fin n → Traceless2C) (hker : InKerA S Y T)
    (Msq : ℝ) (hMsq : ∀ f, S f → (T f).frobSq ≤ Msq) (hMsq_nn : 0 ≤ Msq) :
    activeResidualSq S X T ≤ 16 * stackSqNorm (subList X Y) * Msq := by
  have hb2_bound : ∀ k : Fin m₂,
      (if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then
        frobSq2C (fun i j => cMatMul (T (X.b2 k).fPos).toMat (X.b2 k).val i j -
          cMatMul (X.b2 k).val (adjoint2C (T (X.b2 k).fNeg).toMat) i j) else 0) ≤
        16 * frobSq2C (fun i j => (X.b2 k).val i j - (Y.b2 k).val i j) * Msq := by
    intro k
    by_cases hact : S (X.b2 k).fPos ∧ S (X.b2 k).fNeg
    · let term2 := frobSq2C (fun i j => cMatMul (T (X.b2 k).fPos).toMat (X.b2 k).val i j -
        cMatMul (X.b2 k).val (adjoint2C (T (X.b2 k).fNeg).toMat) i j)
      have hite : (if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then term2 else (0 : ℝ)) = term2 := by
        simp [hact]
      change (if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then term2 else (0 : ℝ)) ≤ _
      rw [hite]
      have hy_act : S (Y.b2 k).fPos ∧ S (Y.b2 k).fNeg := by
        rw [← (hXY2 k).1, ← (hXY2 k).2]; exact hact
      have hker_k := hker.1 k hy_act.1 hy_act.2
      rw [← (hXY2 k).1, ← (hXY2 k).2] at hker_k
      let E := fun i j => (X.b2 k).val i j - (Y.b2 k).val i j
      have hdiff : (fun i j => cMatMul (T (X.b2 k).fPos).toMat (X.b2 k).val i j -
          cMatMul (X.b2 k).val (adjoint2C (T (X.b2 k).fNeg).toMat) i j) =
          fun i j => cMatMul (T (X.b2 k).fPos).toMat E i j -
            cMatMul E (adjoint2C (T (X.b2 k).fNeg).toMat) i j := by
        funext i j
        have hk0 := congrFun (congrFun hker_k i) j
        unfold E
        unfold cMatMul at hk0 ⊢
        simp only [Fin.sum_univ_two, Fin.isValue] at hk0 ⊢
        linear_combination hk0
      dsimp only [term2]
      rw [hdiff]
      have htri := frobNorm2C_add_le (cMatMul (T (X.b2 k).fPos).toMat E)
        (fun i j => -cMatMul E (adjoint2C (T (X.b2 k).fNeg).toMat) i j)
      have hneg_norm : frobNorm2C (fun i j => -cMatMul E (adjoint2C (T (X.b2 k).fNeg).toMat) i j) =
          frobNorm2C (cMatMul E (adjoint2C (T (X.b2 k).fNeg).toMat)) := by
        unfold frobNorm2C frobSq2C; simp only [Complex.normSq_neg]
      rw [hneg_norm] at htri
      have hle1 : frobSq2C (T (X.b2 k).fPos).toMat ≤ Msq := by
        rw [← Traceless2C.frobSq_eq_frobSq2C]
        exact hMsq _ hact.1
      have hle2 : frobSq2C (adjoint2C (T (X.b2 k).fNeg).toMat) ≤ Msq := by
        rw [frobSq2C_adjoint2C, ← Traceless2C.frobSq_eq_frobSq2C]
        exact hMsq _ hact.2
      have hb1 := (frobNorm2C_cMatMul_le (T (X.b2 k).fPos).toMat E).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle1) (frobNorm2C_nonneg _))
      have hb2 := (frobNorm2C_cMatMul_le E (adjoint2C (T (X.b2 k).fNeg).toMat)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle2) (frobNorm2C_nonneg _))
      have hrew_sub : (fun i j => cMatMul (T (X.b2 k).fPos).toMat E i j -
          cMatMul E (adjoint2C (T (X.b2 k).fNeg).toMat) i j) =
          fun i j => cMatMul (T (X.b2 k).fPos).toMat E i j +
            (-cMatMul E (adjoint2C (T (X.b2 k).fNeg).toMat) i j) := funext fun i => funext fun j =>
        sub_eq_add_neg _ _
      have hnorm_tot : frobNorm2C (fun i j => cMatMul (T (X.b2 k).fPos).toMat E i j -
          cMatMul E (adjoint2C (T (X.b2 k).fNeg).toMat) i j) ≤
          2 * Real.sqrt Msq * frobNorm2C E := by
        rw [hrew_sub]; linarith
      have hsq := pow_le_pow_left₀ (frobNorm2C_nonneg _) hnorm_tot 2
      unfold frobNorm2C at hsq
      rw [Real.sq_sqrt (frobSq2C_nonneg _), mul_pow, mul_pow, Real.sq_sqrt hMsq_nn,
        Real.sq_sqrt (frobSq2C_nonneg _)] at hsq
      have he_nn : 0 ≤ frobSq2C E := frobSq2C_nonneg _
      nlinarith [mul_nonneg he_nn hMsq_nn]
    · simp only [hact, ite_false]
      exact mul_nonneg (mul_nonneg (by norm_num) (frobSq2C_nonneg _)) hMsq_nn
  have hb4_bound : ∀ k : Fin m₄,
      (∑ j₁ : Fin 4, ∑ j₂ : Fin 4,
        if j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂) then
          frobSq4 (fun i₁ i₂ p₁ p₂ =>
            actBlock4Slot j₁ (T ((X.b4 k).slotVertex j₁)).toMat (X.b4 k).val i₁ i₂ p₁ p₂ -
            actBlock4Slot j₂ (T ((X.b4 k).slotVertex j₂)).toMat (X.b4 k).val i₁ i₂ p₁ p₂)
        else 0) ≤
        16 * frobSq4 (fun i₁ i₂ p₁ p₂ =>
          (X.b4 k).val i₁ i₂ p₁ p₂ - (Y.b4 k).val i₁ i₂ p₁ p₂) * Msq := by
    intro k
    have hslot_eq : ∀ j : Fin 4, (X.b4 k).slotVertex j = (Y.b4 k).slotVertex j := fun j => by
      rcases j with ⟨_ | _ | _ | _ | r, hr⟩
      · exact (hXY4 k).1
      · exact (hXY4 k).2.1
      · exact (hXY4 k).2.2.1
      · exact (hXY4 k).2.2.2
      · omega
    let E := fun i₁ i₂ p₁ p₂ => (X.b4 k).val i₁ i₂ p₁ p₂ - (Y.b4 k).val i₁ i₂ p₁ p₂
    let fE : Fin 4 → (Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) := fun j =>
      if S ((X.b4 k).slotVertex j) then
        actBlock4Slot j (T ((X.b4 k).slotVertex j)).toMat E
      else fun _ _ _ _ => 0
    have hfE_norm : ∀ j : Fin 4, frobSq4 (fE j) ≤ Msq * frobSq4 E := by
      intro j
      by_cases hj : S ((X.b4 k).slotVertex j)
      · have hite : fE j = actBlock4Slot j (T ((X.b4 k).slotVertex j)).toMat E := by
          simp [fE, hj]
        rw [hite]
        have hM : ∀ v, vecSq2C (mulVec2C (T ((X.b4 k).slotVertex j)).toMat v) ≤
            Msq * vecSq2C v := fun v =>
          (vecSq2C_mulVec2C_le _ v).trans (mul_le_mul_of_nonneg_right (by
            rw [← Traceless2C.frobSq_eq_frobSq2C]; exact hMsq _ hj) (vecSq2C_nonneg _))
        have hMc : ∀ v, vecSq2C (mulVec2C (conjMat2C (T ((X.b4 k).slotVertex j)).toMat) v) ≤
            Msq * vecSq2C v := fun v =>
          (vecSq2C_mulVec2C_le _ v).trans (mul_le_mul_of_nonneg_right (by
            rw [frobSq2C_conjMat2C, ← Traceless2C.frobSq_eq_frobSq2C]; exact hMsq _ hj)
            (vecSq2C_nonneg _))
        rcases j with ⟨_ | _ | _ | _ | r, hr⟩
        · exact frobSq4_actLeg1_le _ Msq hM E
        · exact frobSq4_actLeg2_le _ Msq hM E
        · exact frobSq4_actLeg3Conj_le _ Msq hMc E
        · exact frobSq4_actLeg4Conj_le _ Msq hMc E
        · omega
      · have hite : fE j = fun _ _ _ _ => 0 := by simp [fE, hj]
        rw [hite]
        unfold frobSq4
        simp only [Complex.normSq_zero, Finset.sum_const_zero]
        exact mul_nonneg hMsq_nn (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
          Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)))))
    have hdiff_eq : ∀ j₁ j₂ : Fin 4, j₁ < j₂ → S ((X.b4 k).slotVertex j₁) →
        S ((X.b4 k).slotVertex j₂) →
        (fun i₁ i₂ p₁ p₂ =>
          actBlock4Slot j₁ (T ((X.b4 k).slotVertex j₁)).toMat (X.b4 k).val i₁ i₂ p₁ p₂ -
          actBlock4Slot j₂ (T ((X.b4 k).slotVertex j₂)).toMat (X.b4 k).val i₁ i₂ p₁ p₂) =
        fun i₁ i₂ p₁ p₂ => fE j₁ i₁ i₂ p₁ p₂ - fE j₂ i₁ i₂ p₁ p₂ := by
      intro j₁ j₂ hlt h1 h2
      have hk4 := hker.2 k j₁ j₂ hlt (by rw [← hslot_eq j₁]; exact h1)
        (by rw [← hslot_eq j₂]; exact h2)
      rw [← hslot_eq j₁, ← hslot_eq j₂] at hk4
      have hi1 : fE j₁ = actBlock4Slot j₁ (T ((X.b4 k).slotVertex j₁)).toMat E := by
        simp [fE, h1]
      have hi2 : fE j₂ = actBlock4Slot j₂ (T ((X.b4 k).slotVertex j₂)).toMat E := by
        simp [fE, h2]
      rw [hi1, hi2]
      funext i₁ i₂ p₁ p₂
      have heq := congrFun (congrFun (congrFun (congrFun hk4 i₁) i₂) p₁) p₂
      have hlin : ∀ (j : Fin 4) (M : Fin 2 → Fin 2 → ℂ),
          actBlock4Slot j M E i₁ i₂ p₁ p₂ =
          actBlock4Slot j M (X.b4 k).val i₁ i₂ p₁ p₂ -
            actBlock4Slot j M (Y.b4 k).val i₁ i₂ p₁ p₂ := by
        intro j M
        rcases j with ⟨_ | _ | _ | _ | r, hr⟩
        · unfold actBlock4Slot actLeg1 E; simp only [Fin.sum_univ_two, Fin.isValue]; ring
        · unfold actBlock4Slot actLeg2 E; simp only [Fin.sum_univ_two, Fin.isValue]; ring
        · unfold actBlock4Slot actLeg3Conj E; simp only [Fin.sum_univ_two, Fin.isValue]; ring
        · unfold actBlock4Slot actLeg4Conj E; simp only [Fin.sum_univ_two, Fin.isValue]; ring
        · omega
      rw [hlin, hlin]
      linear_combination heq
    -- Convert 4-tensor norm squared to `Fin 32 → ℝ` norm squared for `fin_sum_pair_sq_eq`:
    let toVec32 : (Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) → Fin 32 → ℝ := fun Z t =>
      let e := (Fintype.equivFin (Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2)).symm t
      let v := Z e.1 e.2.1 e.2.2.1 e.2.2.2.1
      if e.2.2.2.2 = 0 then v.re else v.im
    have htoVec : ∀ Z : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ, vecSqNorm (toVec32 Z) = frobSq4 Z := by
      intro Z
      unfold vecSqNorm toVec32
      let e := (Fintype.equivFin (Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2)).symm
      have heq_sum : ∑ t : Fin 32, (if (e t).2.2.2.2 = 0 then
            (Z (e t).1 (e t).2.1 (e t).2.2.1 (e t).2.2.2.1).re else
            (Z (e t).1 (e t).2.1 (e t).2.2.1 (e t).2.2.2.1).im) ^ 2 =
          ∑ x : Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2,
            (if x.2.2.2.2 = 0 then
              (Z x.1 x.2.1 x.2.2.1 x.2.2.2.1).re else
              (Z x.1 x.2.1 x.2.2.1 x.2.2.2.1).im) ^ 2 :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      change (∑ t : Fin 32, (if (e t).2.2.2.2 = 0 then
            (Z (e t).1 (e t).2.1 (e t).2.2.1 (e t).2.2.2.1).re else
            (Z (e t).1 (e t).2.1 (e t).2.2.1 (e t).2.2.2.1).im) ^ 2) = _
      rw [heq_sum]
      rw [Fintype.sum_prod_type]
      unfold frobSq4
      refine Finset.sum_congr rfl (fun i₁ _ => ?_)
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun i₂ _ => ?_)
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun p₁ _ => ?_)
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun p₂ _ => ?_)
      rw [Fin.sum_univ_two]
      have h0 : (if (0 : Fin 2) = 0 then (Z i₁ i₂ p₁ p₂).re else (Z i₁ i₂ p₁ p₂).im) =
          (Z i₁ i₂ p₁ p₂).re := by simp
      have h1 : (if (1 : Fin 2) = 0 then (Z i₁ i₂ p₁ p₂).re else (Z i₁ i₂ p₁ p₂).im) =
          (Z i₁ i₂ p₁ p₂).im := by simp
      rw [h0, h1, Complex.normSq_apply, sq, sq]
    have htoVec_sub : ∀ Z₁ Z₂ : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ,
        toVec32 (fun i₁ i₂ p₁ p₂ => Z₁ i₁ i₂ p₁ p₂ - Z₂ i₁ i₂ p₁ p₂) =
          fun t => toVec32 Z₁ t - toVec32 Z₂ t := by
      intro Z₁ Z₂; funext t; unfold toVec32
      by_cases h0 : ((Fintype.equivFin (Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2)).symm t).2.2.2.2 = 0
      · simp only [h0, ite_true, Complex.sub_re]
      · simp only [h0, ite_false, Complex.sub_im]
    -- Each `(j₁ < j₂)` pair appears twice in `∑ j₁, ∑ j₂, frobSq4 (fE j₁ - fE j₂)` (symmetry):
    have hpair_le : ∑ j₁ : Fin 4, ∑ j₂ : Fin 4,
        (if j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂) then
          frobSq4 (fun i₁ i₂ p₁ p₂ =>
            actBlock4Slot j₁ (T ((X.b4 k).slotVertex j₁)).toMat (X.b4 k).val i₁ i₂ p₁ p₂ -
            actBlock4Slot j₂ (T ((X.b4 k).slotVertex j₂)).toMat (X.b4 k).val i₁ i₂ p₁ p₂)
        else 0) ≤ (1 / 2 : ℝ) * ∑ j₁ : Fin 4, ∑ j₂ : Fin 4,
          frobSq4 (fun i₁ i₂ p₁ p₂ => fE j₁ i₁ i₂ p₁ p₂ - fE j₂ i₁ i₂ p₁ p₂) := by
      have hterm : ∀ j₁ j₂ : Fin 4,
          (if j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂) then
            frobSq4 (fun i₁ i₂ p₁ p₂ =>
              actBlock4Slot j₁ (T ((X.b4 k).slotVertex j₁)).toMat (X.b4 k).val i₁ i₂ p₁ p₂ -
              actBlock4Slot j₂ (T ((X.b4 k).slotVertex j₂)).toMat (X.b4 k).val i₁ i₂ p₁ p₂)
          else 0) ≤ (1 / 2 : ℝ) * (frobSq4 (fun i₁ i₂ p₁ p₂ => fE j₁ i₁ i₂ p₁ p₂ -
            fE j₂ i₁ i₂ p₁ p₂) + frobSq4 (fun i₁ i₂ p₁ p₂ => fE j₂ i₁ i₂ p₁ p₂ -
            fE j₁ i₁ i₂ p₁ p₂)) := by
        intro j₁ j₂
        have hsymm : frobSq4 (fun i₁ i₂ p₁ p₂ => fE j₂ i₁ i₂ p₁ p₂ - fE j₁ i₁ i₂ p₁ p₂) =
            frobSq4 (fun i₁ i₂ p₁ p₂ => fE j₁ i₁ i₂ p₁ p₂ - fE j₂ i₁ i₂ p₁ p₂) := by
          unfold frobSq4
          refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
            Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))))
          rw [← Complex.normSq_neg]; congr 1; ring
        rw [hsymm]
        have hf_nn : 0 ≤ frobSq4 (fun i₁ i₂ p₁ p₂ =>
            fE j₁ i₁ i₂ p₁ p₂ - fE j₂ i₁ i₂ p₁ p₂) := by
          unfold frobSq4
          exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
            Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
              Complex.normSq_nonneg _))))
        split_ifs with h
        · rw [hdiff_eq j₁ j₂ h.1 h.2.1 h.2.2]
          linarith
        · linarith
      -- Actually each ordered pair with `j₁ < j₂` has `j₂ < j₁` false, so summing over `(j₁, j₂)`
      -- gives at most `1/2 * ∑_{j₁, j₂} frobSq4 (fE j₁ - fE j₂)` by disjointness of `j₁ < j₂`
      -- and `j₂ < j₁`!
      have hdisj : ∀ j₁ j₂ : Fin 4,
          (if j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂) then
            frobSq4 (fun i₁ i₂ p₁ p₂ =>
              actBlock4Slot j₁ (T ((X.b4 k).slotVertex j₁)).toMat (X.b4 k).val i₁ i₂ p₁ p₂ -
              actBlock4Slot j₂ (T ((X.b4 k).slotVertex j₂)).toMat (X.b4 k).val i₁ i₂ p₁ p₂)
          else 0) +
          (if j₂ < j₁ ∧ S ((X.b4 k).slotVertex j₂) ∧ S ((X.b4 k).slotVertex j₁) then
            frobSq4 (fun i₁ i₂ p₁ p₂ =>
              actBlock4Slot j₂ (T ((X.b4 k).slotVertex j₂)).toMat (X.b4 k).val i₁ i₂ p₁ p₂ -
              actBlock4Slot j₁ (T ((X.b4 k).slotVertex j₁)).toMat (X.b4 k).val i₁ i₂ p₁ p₂)
          else 0) ≤ frobSq4 (fun i₁ i₂ p₁ p₂ => fE j₁ i₁ i₂ p₁ p₂ - fE j₂ i₁ i₂ p₁ p₂) := by
        intro j₁ j₂
        have hf_nn : 0 ≤ frobSq4 (fun i₁ i₂ p₁ p₂ =>
            fE j₁ i₁ i₂ p₁ p₂ - fE j₂ i₁ i₂ p₁ p₂) := by
          unfold frobSq4
          exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
            Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
              Complex.normSq_nonneg _))))
        have hsymm : frobSq4 (fun i₁ i₂ p₁ p₂ => fE j₂ i₁ i₂ p₁ p₂ - fE j₁ i₁ i₂ p₁ p₂) =
            frobSq4 (fun i₁ i₂ p₁ p₂ => fE j₁ i₁ i₂ p₁ p₂ - fE j₂ i₁ i₂ p₁ p₂) := by
          unfold frobSq4
          refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
            Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))))
          rw [← Complex.normSq_neg]; congr 1; ring
        split_ifs with h12 h21 h21'
        · exact False.elim (lt_asymm h12.1 h21.1)
        · rw [add_zero, hdiff_eq j₁ j₂ h12.1 h12.2.1 h12.2.2]
        · rw [zero_add, hdiff_eq j₂ j₁ h21'.1 h21'.2.1 h21'.2.2, hsymm]
        · rw [zero_add]; exact hf_nn
      let g := fun j₁ j₂ : Fin 4 =>
        if j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂) then
          frobSq4 (fun i₁ i₂ p₁ p₂ =>
            actBlock4Slot j₁ (T ((X.b4 k).slotVertex j₁)).toMat (X.b4 k).val i₁ i₂ p₁ p₂ -
            actBlock4Slot j₂ (T ((X.b4 k).slotVertex j₂)).toMat (X.b4 k).val i₁ i₂ p₁ p₂)
        else 0
      have hcomm : ∑ j₁ : Fin 4, ∑ j₂ : Fin 4, g j₂ j₁ = ∑ j₁ : Fin 4, ∑ j₂ : Fin 4, g j₁ j₂ :=
        Finset.sum_comm
      have h2g : 2 * (∑ j₁ : Fin 4, ∑ j₂ : Fin 4, g j₁ j₂) ≤
          ∑ j₁ : Fin 4, ∑ j₂ : Fin 4,
            frobSq4 (fun i₁ i₂ p₁ p₂ => fE j₁ i₁ i₂ p₁ p₂ - fE j₂ i₁ i₂ p₁ p₂) := by
        calc
          2 * (∑ j₁ : Fin 4, ∑ j₂ : Fin 4, g j₁ j₂)
              = (∑ j₁ : Fin 4, ∑ j₂ : Fin 4, g j₁ j₂) +
                (∑ j₁ : Fin 4, ∑ j₂ : Fin 4, g j₂ j₁) := by rw [hcomm]; ring
          _ = ∑ j₁ : Fin 4, ∑ j₂ : Fin 4, (g j₁ j₂ + g j₂ j₁) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl (fun _ _ => (Finset.sum_add_distrib).symm)
          _ ≤ ∑ j₁ : Fin 4, ∑ j₂ : Fin 4,
                frobSq4 (fun i₁ i₂ p₁ p₂ => fE j₁ i₁ i₂ p₁ p₂ - fE j₂ i₁ i₂ p₁ p₂) :=
                Finset.sum_le_sum (fun j₁ _ => Finset.sum_le_sum (fun j₂ _ => hdisj j₁ j₂))
      have _ := hterm
      linarith
    have hsum_all : ∑ j₁ : Fin 4, ∑ j₂ : Fin 4,
        frobSq4 (fun i₁ i₂ p₁ p₂ => fE j₁ i₁ i₂ p₁ p₂ - fE j₂ i₁ i₂ p₁ p₂) ≤
        32 * Msq * frobSq4 E := by
      have hrew : ∑ j₁ : Fin 4, ∑ j₂ : Fin 4,
          frobSq4 (fun i₁ i₂ p₁ p₂ => fE j₁ i₁ i₂ p₁ p₂ - fE j₂ i₁ i₂ p₁ p₂) =
          ∑ j₁ : Fin 4, ∑ j₂ : Fin 4, vecSqNorm (fun t => toVec32 (fE j₁) t -
            toVec32 (fE j₂) t) := by
        refine Finset.sum_congr rfl (fun j₁ _ => Finset.sum_congr rfl (fun j₂ _ => ?_))
        rw [← htoVec (fun i₁ i₂ p₁ p₂ => fE j₁ i₁ i₂ p₁ p₂ - fE j₂ i₁ i₂ p₁ p₂), htoVec_sub]
      rw [hrew, fin_sum_pair_sq_eq]
      have hsub_le : 2 * ((4 : ℕ) : ℝ) * (∑ j : Fin 4, vecSqNorm (toVec32 (fE j))) -
          2 * vecSqNorm (fun t => ∑ j : Fin 4, toVec32 (fE j) t) ≤
          2 * 4 * (4 * (Msq * frobSq4 E)) := by
        have hvn : 0 ≤ vecSqNorm (fun t => ∑ j : Fin 4, toVec32 (fE j) t) := vecSqNorm_nonneg _
        have hsum_f : ∑ j : Fin 4, vecSqNorm (toVec32 (fE j)) ≤ 4 * (Msq * frobSq4 E) := by
          have h1 : ∑ j : Fin 4, vecSqNorm (toVec32 (fE j)) = ∑ j : Fin 4, frobSq4 (fE j) :=
            Finset.sum_congr rfl (fun j _ => htoVec (fE j))
          rw [h1]
          calc
            ∑ j : Fin 4, frobSq4 (fE j) ≤ ∑ _ : Fin 4, Msq * frobSq4 E :=
              Finset.sum_le_sum (fun j _ => hfE_norm j)
            _ = 4 * (Msq * frobSq4 E) := by simp only [Finset.sum_const, Finset.card_fin,
              nsmul_eq_mul, Nat.cast_ofNat]
        norm_num at *
        linarith
      linarith
    linarith
  unfold activeResidualSq stackSqNorm subList
  have hrew : 16 * ((∑ k : Fin m₂, frobSq2C (fun i j => (X.b2 k).val i j - (Y.b2 k).val i j)) +
      (∑ k : Fin m₄, frobSq4 (fun i₁ i₂ p₁ p₂ =>
        (X.b4 k).val i₁ i₂ p₁ p₂ - (Y.b4 k).val i₁ i₂ p₁ p₂))) * Msq =
      (∑ k : Fin m₂, 16 * frobSq2C (fun i j => (X.b2 k).val i j - (Y.b2 k).val i j) * Msq) +
      (∑ k : Fin m₄, 16 * frobSq4 (fun i₁ i₂ p₁ p₂ =>
        (X.b4 k).val i₁ i₂ p₁ p₂ - (Y.b4 k).val i₁ i₂ p₁ p₂) * Msq) := by
    rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  rw [hrew]
  exact add_le_add (Finset.sum_le_sum (fun k _ => hb2_bound k))
    (Finset.sum_le_sum (fun k _ => hb4_bound k))

/-- Real 6-vector representation of a `Traceless2C`. -/
def tracelessToReal6 (T : Traceless2C) : Fin 6 → ℝ
  | ⟨0, _⟩ => T.p.re
  | ⟨1, _⟩ => T.p.im
  | ⟨2, _⟩ => T.b.re
  | ⟨3, _⟩ => T.b.im
  | ⟨4, _⟩ => T.c.re
  | ⟨5, _⟩ => T.c.im

/-- Reconstruct a `Traceless2C` from 6 real coordinates. -/
def real6ToTraceless (v : Fin 6 → ℝ) : Traceless2C :=
  ⟨⟨v 0, v 1⟩, ⟨v 2, v 3⟩, ⟨v 4, v 5⟩⟩

lemma frobSq_real6ToTraceless (v : Fin 6 → ℝ) :
    (real6ToTraceless v).frobSq =
      2 * ((v 0) ^ 2 + (v 1) ^ 2) + (v 2) ^ 2 + (v 3) ^ 2 + (v 4) ^ 2 + (v 5) ^ 2 := by
  unfold Traceless2C.frobSq real6ToTraceless
  simp only [Complex.normSq_apply, sq]
  ring

/-- **Claim I14 (Equation 72, Complete Family of Positive-Margin Obstruction Certificates)**:
1. Exclusion: If for some nonempty `S`, vertex `o ∈ S`, `w ≥ 0`, and `δ > 0`, the quadratic
   form `activeResidualSq S X T - 16 * δ^2 * ∑_{f ∈ S} ‖T_f‖_F² - w * (T o).q.re` is strictly
   positive for every nonzero `T` supported on `S`, then NO `Y` in the closed `δ`-ball
   `‖Y - X‖_stack ≤ δ` admits a normalized compatible tuple on `S`.
2. Completeness: Conversely, if `S` (`o ∈ S`) has no nonzero kernel vector (`ker A_S = 0`) or
   satisfies `(T o).q.re < 0` on every nonzero `T ∈ ker A_S` (no normalized or nilpotent
   direction), then there exist `w ≥ 0` and `δ > 0` for which the positive-margin certificate
   `(72)` holds strictly. -/
theorem i14_positive_margin_obstruction {n m₂ m₄ : ℕ} (S : Fin n → Prop) [DecidablePred S]
    (X : WhitenedList n m₂ m₄) (o : Fin n) (ho : S o) :
    (∀ (w δ : ℝ), 0 ≤ w → 0 < δ →
      (∀ T : Fin n → Traceless2C, (∀ f, ¬ S f → T f = ⟨0, 0, 0⟩) →
        (∃ f, S f ∧ T f ≠ ⟨0, 0, 0⟩) →
        16 * δ ^ 2 * (∑ f : Fin n, if S f then (T f).frobSq else 0) + w * (T o).q.re <
          activeResidualSq S X T) →
      ∀ Y : WhitenedList n m₂ m₄,
        (∀ k, (X.b2 k).fPos = (Y.b2 k).fPos ∧ (X.b2 k).fNeg = (Y.b2 k).fNeg) →
        (∀ k, (X.b4 k).f₁ = (Y.b4 k).f₁ ∧ (X.b4 k).f₂ = (Y.b4 k).f₂ ∧
          (X.b4 k).g₁ = (Y.b4 k).g₁ ∧ (X.b4 k).g₂ = (Y.b4 k).g₂) →
        stackNorm (subList Y X) ≤ δ → ¬ ∃ T, IsCompatibleS S Y T) ∧
    ((∀ T : Fin n → Traceless2C, InKerA S X T → (∃ f, S f ∧ T f ≠ ⟨0, 0, 0⟩) →
        (T o).q.re < 0) →
      ∃ w δ : ℝ, 0 ≤ w ∧ 0 < δ ∧
        ∀ T : Fin n → Traceless2C, (∀ f, ¬ S f → T f = ⟨0, 0, 0⟩) →
          (∃ f, S f ∧ T f ≠ ⟨0, 0, 0⟩) →
          16 * δ ^ 2 * (∑ f : Fin n, if S f then (T f).frobSq else 0) + w * (T o).q.re <
            activeResidualSq S X T) := by
  refine ⟨?_, ?_⟩
  · rintro w δ hw hδ hcert Y hXY2 hXY4 hdist ⟨T, hker, hq⟩
    let T_S : Fin n → Traceless2C := fun f => if S f then T f else ⟨0, 0, 0⟩
    have hT_supp : ∀ f, ¬ S f → T_S f = ⟨0, 0, 0⟩ := fun f hf => by simp [T_S, hf]
    have hT_o : T_S o = T o := by simp [T_S, ho]
    have hT_q : (T_S o).q = 1 := by rw [hT_o]; exact hq o ho
    have hT_nz : ∃ f, S f ∧ T_S f ≠ ⟨0, 0, 0⟩ := by
      refine ⟨o, ho, ?_⟩
      intro h0
      have hq0 : (T_S o).q = 0 := by rw [h0]; unfold Traceless2C.q; simp only [ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
      rw [hT_q] at hq0
      exact one_ne_zero hq0
    have hkerS : InKerA S Y T_S := by
      refine ⟨fun k hp hn => ?_, fun k j₁ j₂ hj h1 h2 => ?_⟩
      · have hp' : S (Y.b2 k).fPos := hp
        have hn' : S (Y.b2 k).fNeg := hn
        have h1 : T_S (Y.b2 k).fPos = T (Y.b2 k).fPos := by simp [T_S, hp']
        have h2 : T_S (Y.b2 k).fNeg = T (Y.b2 k).fNeg := by simp [T_S, hn']
        rw [h1, h2]; exact hker.1 k hp hn
      · have h1' : T_S ((Y.b4 k).slotVertex j₁) = T ((Y.b4 k).slotVertex j₁) := by
          simp [T_S, h1]
        have h2' : T_S ((Y.b4 k).slotVertex j₂) = T ((Y.b4 k).slotVertex j₂) := by
          simp [T_S, h2]
        rw [h1', h2']; exact hker.2 k j₁ j₂ hj h1 h2
    let Msq : ℝ := ∑ f : Fin n, if S f then (T_S f).frobSq else 0
    have hMsq : ∀ f, S f → (T_S f).frobSq ≤ Msq := fun f hf => by
      unfold Msq
      have hle : (if S f then (T_S f).frobSq else 0) ≤
          ∑ g : Fin n, if S g then (T_S g).frobSq else 0 := by
        refine Finset.single_le_sum (f := fun g => if S g then (T_S g).frobSq else 0)
          (fun g _ => ?_) (Finset.mem_univ f)
        by_cases hg : S g
        · have hite : (if S g then (T_S g).frobSq else 0) = (T_S g).frobSq := by simp [hg]
          rw [hite]; exact (T_S g).frobSq_nonneg
        · have hite : (if S g then (T_S g).frobSq else 0) = 0 := by simp [hg]
          rw [hite]
      have hite : (if S f then (T_S f).frobSq else 0) = (T_S f).frobSq := by simp [hf]
      rwa [hite] at hle
    have hMsq_nn : 0 ≤ Msq := (T_S o).frobSq_nonneg.trans (hMsq o ho)
    have hbd := i14_active_slot_perturbation_bound S X Y hXY2 hXY4 T_S hkerS Msq hMsq hMsq_nn
    have hsq_dist : stackSqNorm (subList X Y) ≤ δ ^ 2 := by
      have hsymm : stackSqNorm (subList X Y) = stackSqNorm (subList Y X) :=
        stackSqNorm_sub_symm X Y
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdist 2
      unfold stackNorm at hsq
      rwa [Real.sq_sqrt (stackSqNorm_nonneg _), ← hsymm] at hsq
    have h16 : 16 * stackSqNorm (subList X Y) * Msq ≤ 16 * δ ^ 2 * Msq := by
      have h1 : 16 * stackSqNorm (subList X Y) ≤ 16 * δ ^ 2 := by linarith
      exact mul_le_mul_of_nonneg_right h1 hMsq_nn
    have hcert_T := hcert T_S hT_supp hT_nz
    have hq_re : (T_S o).q.re = 1 := by rw [hT_q, Complex.one_re]
    rw [hq_re, mul_one] at hcert_T
    linarith
  · intro hfail
    -- Build compact unit sphere in `Fin n → Fin 6 → ℝ`:
    let frob6 : (Fin 6 → ℝ) → ℝ := fun v =>
      2 * ((v 0) ^ 2 + (v 1) ^ 2) + (v 2) ^ 2 + (v 3) ^ 2 + (v 4) ^ 2 + (v 5) ^ 2
    let normSum : (Fin n → Fin 6 → ℝ) → ℝ := fun u =>
      ∑ f : Fin n, if S f then frob6 (u f) else 0
    let Box : Set (Fin n → Fin 6 → ℝ) :=
      Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1))
    let Sphere : Set (Fin n → Fin 6 → ℝ) :=
      { u | (∀ f, ¬ S f → ∀ k, u f k = 0) ∧ normSum u = 1 }
    have hBox_cpt : IsCompact Box :=
      isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
    have hfrob6_nn : ∀ v, 0 ≤ frob6 v := fun v => by unfold frob6; positivity
    have hSphere_sub : Sphere ⊆ Box := by
      intro u hu f _ k _
      by_cases hf : S f
      · have hle : frob6 (u f) ≤ normSum u := by
          have hs : (if S f then frob6 (u f) else 0) ≤
              ∑ g : Fin n, if S g then frob6 (u g) else 0 :=
            Finset.single_le_sum (f := fun g => if S g then frob6 (u g) else 0) (fun g _ => by
              by_cases hg : S g
              · have hite : (if S g then frob6 (u g) else 0) = frob6 (u g) := by simp [hg]
                rw [hite]; exact hfrob6_nn _
              · have hite : (if S g then frob6 (u g) else 0) = 0 := by simp [hg]
                rw [hite]) (Finset.mem_univ f)
          have hite : (if S f then frob6 (u f) else 0) = frob6 (u f) := by simp [hf]
          rwa [hite] at hs
        rw [hu.2] at hle
        have hsq1 : (u f k) ^ 2 ≤ 1 := by
          unfold frob6 at hle
          have hnn_all : 0 ≤ (u f 0) ^ 2 ∧ 0 ≤ (u f 1) ^ 2 ∧ 0 ≤ (u f 2) ^ 2 ∧
              0 ≤ (u f 3) ^ 2 ∧ 0 ≤ (u f 4) ^ 2 ∧ 0 ≤ (u f 5) ^ 2 :=
            ⟨sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _⟩
          rcases k with ⟨_ | _ | _ | _ | _ | _ | r, hr⟩
          · change (u f 0) ^ 2 ≤ 1; linarith
          · change (u f 1) ^ 2 ≤ 1; linarith
          · change (u f 2) ^ 2 ≤ 1; linarith
          · change (u f 3) ^ 2 ≤ 1; linarith
          · change (u f 4) ^ 2 ≤ 1; linarith
          · change (u f 5) ^ 2 ≤ 1; linarith
          · omega
        exact abs_le.mp ((sq_le_one_iff_abs_le_one _).mp hsq1)
      · rw [hu.1 f hf k]; exact ⟨by norm_num, by norm_num⟩
    have hcont_frob6 : ∀ f : Fin n, Continuous (fun u : Fin n → Fin 6 → ℝ => frob6 (u f)) := by
      intro f
      have hc : ∀ idx : Fin 6, Continuous (fun u : Fin n → Fin 6 → ℝ => u f idx) := fun idx =>
        (continuous_apply idx).comp (continuous_apply f)
      unfold frob6
      exact (((((continuous_const.mul (((hc 0).pow 2).add ((hc 1).pow 2))).add
        ((hc 2).pow 2)).add ((hc 3).pow 2)).add ((hc 4).pow 2)).add ((hc 5).pow 2))
    have hcont_normSum : Continuous normSum := by
      unfold normSum
      refine continuous_sum_univ _ (fun f => ?_)
      by_cases hf : S f
      · have hite : (fun u : Fin n → Fin 6 → ℝ => if S f then frob6 (u f) else 0) =
            fun u => frob6 (u f) := by funext u; simp [hf]
        rw [hite]; exact hcont_frob6 f
      · have hite : (fun u : Fin n → Fin 6 → ℝ => if S f then frob6 (u f) else 0) =
            fun _ => 0 := by funext u; simp [hf]
        rw [hite]; exact continuous_const
    have hSphere_closed : IsClosed Sphere := by
      have h_eq : Sphere = (⋂ f : Fin n, ⋂ k : Fin 6,
          { u : Fin n → Fin 6 → ℝ | S f ∨ u f k = 0 }) ∩
          { u | normSum u = 1 } := by
        ext u
        simp only [Sphere, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun f k => ?_, h2⟩
          by_cases hf : S f
          · exact Or.inl hf
          · exact Or.inr (h1 f hf k)
        · rintro ⟨h1, h2⟩
          refine ⟨fun f hf k => ?_, h2⟩
          exact (h1 f k).resolve_left hf
      rw [h_eq]
      refine IsClosed.inter ?_ (isClosed_eq hcont_normSum continuous_const)
      refine isClosed_iInter (fun f => isClosed_iInter (fun k => ?_))
      by_cases hf : S f
      · have huniv : { u : Fin n → Fin 6 → ℝ | S f ∨ u f k = 0 } = Set.univ := by
          ext u; simp [hf]
        rw [huniv]; exact isClosed_univ
      · have heq : { u : Fin n → Fin 6 → ℝ | S f ∨ u f k = 0 } = { u | u f k = 0 } := by
          ext u; simp [hf]
        rw [heq]
        exact isClosed_eq ((continuous_apply k).comp (continuous_apply f)) continuous_const
    have hSphere_cpt : IsCompact Sphere := hBox_cpt.of_isClosed_subset hSphere_closed hSphere_sub
    have hSphere_ne : Sphere.Nonempty := by
      let u₀ : Fin n → Fin 6 → ℝ := fun f k => if f = o ∧ k = 2 then 1 else 0
      refine ⟨u₀, ?_, ?_⟩
      · intro f hf k
        have hne : f ≠ o := fun h => hf (by rw [h]; exact ho)
        simp [u₀, hne]
      · unfold normSum
        have hterm : ∀ f : Fin n, (if S f then frob6 (u₀ f) else 0) = if f = o then 1 else 0 := by
          intro f
          by_cases hfo : f = o
          · subst hfo
            have h0 : u₀ f 0 = 0 := by simp [u₀]
            have h1 : u₀ f 1 = 0 := by simp [u₀]
            have h2 : u₀ f 2 = 1 := by simp [u₀]
            have h3 : u₀ f 3 = 0 := by simp [u₀]
            have h4 : u₀ f 4 = 0 := by simp [u₀]
            have h5 : u₀ f 5 = 0 := by simp [u₀]
            have hfrob : frob6 (u₀ f) = 1 := by
              unfold frob6; rw [h0, h1, h2, h3, h4, h5]; norm_num
            simp [ho, hfrob]
          · have hf0 : ∀ k, u₀ f k = 0 := fun k => by simp [u₀, hfo]
            have hfrob : frob6 (u₀ f) = 0 := by
              unfold frob6; rw [hf0 0, hf0 1, hf0 2, hf0 3, hf0 4, hf0 5]; norm_num
            by_cases hsf : S f
            · simp [hsf, hfrob, hfo]
            · simp [hsf, hfo]
        rw [Finset.sum_congr rfl (fun f _ => hterm f)]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    -- Continuity of `resFn u = activeResidualSq S X (fun f => real6ToTraceless (u f))`
    -- and `qFn u = (real6ToTraceless (u o)).q.re`:
    let resFn : (Fin n → Fin 6 → ℝ) → ℝ :=
      fun u => activeResidualSq S X (fun f => real6ToTraceless (u f))
    let qFn : (Fin n → Fin 6 → ℝ) → ℝ :=
      fun u => (real6ToTraceless (u o)).q.re
    have hcont_cprod : ∀ (f g h k : (Fin n → Fin 6 → ℝ) → ℝ),
        Continuous f → Continuous g → Continuous h → Continuous k →
        Continuous (fun u => f u * h u + (-1) * (g u * k u)) ∧
        Continuous (fun u => f u * k u + g u * h u) := by
      intro f g h k hf hg hh hk
      exact ⟨(hf.mul hh).add ((continuous_const (y := (-1 : ℝ))).mul (hg.mul hk)),
        (hf.mul hk).add (hg.mul hh)⟩
    have hcont_T : ∀ f i j,
        Continuous (fun u : Fin n → Fin 6 → ℝ => ((real6ToTraceless (u f)).toMat i j).re) ∧
        Continuous (fun u : Fin n → Fin 6 → ℝ => ((real6ToTraceless (u f)).toMat i j).im) := by
      intro f i j
      have hc : ∀ idx : Fin 6, Continuous (fun u : Fin n → Fin 6 → ℝ => u f idx) := fun idx =>
        (continuous_apply idx).comp (continuous_apply f)
      unfold Traceless2C.toMat real6ToTraceless mat2C
      rcases i with ⟨_ | _ | r, hr⟩ <;> rcases j with ⟨_ | _ | s, hs⟩
      · exact ⟨hc 0, hc 1⟩
      · exact ⟨hc 2, hc 3⟩
      · omega
      · exact ⟨hc 4, hc 5⟩
      · exact ⟨(hc 0).neg, (hc 1).neg⟩
      · omega
      · omega
      · omega
      · omega
    have hcont_qFn : Continuous qFn := by
      have hrew : qFn = fun u => ((u o 0 * u o 0 + (-1) * (u o 1 * u o 1)) +
          (u o 2 * u o 4 + (-1) * (u o 3 * u o 5))) := by
        funext u; unfold qFn Traceless2C.q real6ToTraceless
        simp only [sq, Complex.add_re, Complex.mul_re]; ring
      have hc : ∀ idx : Fin 6, Continuous (fun u : Fin n → Fin 6 → ℝ => u o idx) := fun idx =>
        (continuous_apply idx).comp (continuous_apply o)
      rw [hrew]
      exact ((hcont_cprod _ _ _ _ (hc 0) (hc 1) (hc 0) (hc 1)).1).add
        ((hcont_cprod _ _ _ _ (hc 2) (hc 3) (hc 4) (hc 5)).1)
    have hcont_resFn : Continuous resFn := by
      have hcont_ns : ∀ (z : (Fin n → Fin 6 → ℝ) → ℂ),
          Continuous (fun u => (z u).re) → Continuous (fun u => (z u).im) →
          Continuous (fun u => Complex.normSq (z u)) := by
        intro z hzr hzi
        have hrew : (fun u => Complex.normSq (z u)) =
            fun u => (z u).re * (z u).re + (z u).im * (z u).im := by
          funext u; simp only [Complex.normSq_apply]
        rw [hrew]; exact (hzr.mul hzr).add (hzi.mul hzi)
      have hcont_mul : ∀ (A B : (Fin n → Fin 6 → ℝ) → Fin 2 → Fin 2 → ℂ),
          (∀ a b, Continuous (fun u => (A u a b).re) ∧ Continuous (fun u => (A u a b).im)) →
          (∀ a b, Continuous (fun u => (B u a b).re) ∧ Continuous (fun u => (B u a b).im)) →
          ∀ a b, Continuous (fun u => (cMatMul (A u) (B u) a b).re) ∧
            Continuous (fun u => (cMatMul (A u) (B u) a b).im) := by
        intro A B hA hB a b
        have p0 := hcont_cprod _ _ _ _ (hA a 0).1 (hA a 0).2 (hB 0 b).1 (hB 0 b).2
        have p1 := hcont_cprod _ _ _ _ (hA a 1).1 (hA a 1).2 (hB 1 b).1 (hB 1 b).2
        have hr : (fun u => (cMatMul (A u) (B u) a b).re) = fun u =>
            ((A u a 0).re * (B u 0 b).re + (-1) * ((A u a 0).im * (B u 0 b).im)) +
            ((A u a 1).re * (B u 1 b).re + (-1) * ((A u a 1).im * (B u 1 b).im)) := by
          funext u; unfold cMatMul; simp only [Fin.sum_univ_two, Fin.isValue,
            Complex.add_re, Complex.mul_re]; ring
        have hi : (fun u => (cMatMul (A u) (B u) a b).im) = fun u =>
            ((A u a 0).re * (B u 0 b).im + (A u a 0).im * (B u 0 b).re) +
            ((A u a 1).re * (B u 1 b).im + (A u a 1).im * (B u 1 b).re) := by
          funext u; unfold cMatMul; simp only [Fin.sum_univ_two, Fin.isValue,
            Complex.add_im, Complex.mul_im] <;> ring
        rw [hr, hi]; exact ⟨p0.1.add p1.1, p0.2.add p1.2⟩
      have hc_b2 : Continuous (fun u : Fin n → Fin 6 → ℝ => ∑ k : Fin m₂,
          if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then
            frobSq2C (fun i j =>
              cMatMul (real6ToTraceless (u (X.b2 k).fPos)).toMat (X.b2 k).val i j -
              cMatMul (X.b2 k).val (adjoint2C (real6ToTraceless (u (X.b2 k).fNeg)).toMat) i j)
          else 0) := by
        refine continuous_sum_univ _ (fun k => ?_)
        by_cases hact : S (X.b2 k).fPos ∧ S (X.b2 k).fNeg
        · have hite : (fun u : Fin n → Fin 6 → ℝ => if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then
              frobSq2C (fun i j =>
                cMatMul (real6ToTraceless (u (X.b2 k).fPos)).toMat (X.b2 k).val i j -
                cMatMul (X.b2 k).val
                  (adjoint2C (real6ToTraceless (u (X.b2 k).fNeg)).toMat) i j)
              else 0) = fun u => frobSq2C (fun i j =>
                cMatMul (real6ToTraceless (u (X.b2 k).fPos)).toMat (X.b2 k).val i j -
                cMatMul (X.b2 k).val
                  (adjoint2C (real6ToTraceless (u (X.b2 k).fNeg)).toMat) i j) := by
            funext u; simp [hact]
          rw [hite]
          have hX_c : ∀ a b, Continuous (fun _ : Fin n → Fin 6 → ℝ => ((X.b2 k).val a b).re) ∧
              Continuous (fun _ : Fin n → Fin 6 → ℝ => ((X.b2 k).val a b).im) :=
            fun _ _ => ⟨continuous_const, continuous_const⟩
          have hadj_c : ∀ a b, Continuous (fun u : Fin n → Fin 6 → ℝ =>
                (adjoint2C (real6ToTraceless (u (X.b2 k).fNeg)).toMat a b).re) ∧
              Continuous (fun u : Fin n → Fin 6 → ℝ =>
                (adjoint2C (real6ToTraceless (u (X.b2 k).fNeg)).toMat a b).im) := by
            intro a b; unfold adjoint2C; simp only [Complex.conj_re, Complex.conj_im]
            exact ⟨(hcont_T _ b a).1, (hcont_T _ b a).2.neg⟩
          have hm1 := hcont_mul _ _ (hcont_T (X.b2 k).fPos) hX_c
          have hm2 := hcont_mul _ _ hX_c hadj_c
          have hdiff_c : ∀ i j, Continuous (fun u : Fin n → Fin 6 → ℝ =>
                (cMatMul (real6ToTraceless (u (X.b2 k).fPos)).toMat (X.b2 k).val i j -
                  cMatMul (X.b2 k).val
                    (adjoint2C (real6ToTraceless (u (X.b2 k).fNeg)).toMat) i j).re) ∧
              Continuous (fun u : Fin n → Fin 6 → ℝ =>
                (cMatMul (real6ToTraceless (u (X.b2 k).fPos)).toMat (X.b2 k).val i j -
                  cMatMul (X.b2 k).val
                    (adjoint2C (real6ToTraceless (u (X.b2 k).fNeg)).toMat) i j).im) := by
            intro i j
            have hr : (fun u : Fin n → Fin 6 → ℝ =>
                (cMatMul (real6ToTraceless (u (X.b2 k).fPos)).toMat (X.b2 k).val i j -
                  cMatMul (X.b2 k).val
                    (adjoint2C (real6ToTraceless (u (X.b2 k).fNeg)).toMat) i j).re) =
                fun u : Fin n → Fin 6 → ℝ =>
                  (cMatMul (real6ToTraceless (u (X.b2 k).fPos)).toMat (X.b2 k).val i j).re +
                  (-1) * (cMatMul (X.b2 k).val
                    (adjoint2C (real6ToTraceless (u (X.b2 k).fNeg)).toMat) i j).re := by
              funext u; rw [Complex.sub_re]; ring
            have hi : (fun u : Fin n → Fin 6 → ℝ =>
                (cMatMul (real6ToTraceless (u (X.b2 k).fPos)).toMat (X.b2 k).val i j -
                  cMatMul (X.b2 k).val
                    (adjoint2C (real6ToTraceless (u (X.b2 k).fNeg)).toMat) i j).im) =
                fun u : Fin n → Fin 6 → ℝ =>
                  (cMatMul (real6ToTraceless (u (X.b2 k).fPos)).toMat (X.b2 k).val i j).im +
                  (-1) * (cMatMul (X.b2 k).val
                    (adjoint2C (real6ToTraceless (u (X.b2 k).fNeg)).toMat) i j).im := by
              funext u; rw [Complex.sub_im]; ring
            rw [hr, hi]
            exact ⟨(hm1 i j).1.add ((continuous_const (y := (-1 : ℝ))).mul (hm2 i j).1),
              (hm1 i j).2.add ((continuous_const (y := (-1 : ℝ))).mul (hm2 i j).2)⟩
          unfold frobSq2C
          have c00 := hcont_ns _ (hdiff_c 0 0).1 (hdiff_c 0 0).2
          have c01 := hcont_ns _ (hdiff_c 0 1).1 (hdiff_c 0 1).2
          have c10 := hcont_ns _ (hdiff_c 1 0).1 (hdiff_c 1 0).2
          have c11 := hcont_ns _ (hdiff_c 1 1).1 (hdiff_c 1 1).2
          exact ((c00.add c01).add c10).add c11
        · have hite : (fun u : Fin n → Fin 6 → ℝ =>
              if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then
                frobSq2C (fun i j =>
                  cMatMul (real6ToTraceless (u (X.b2 k).fPos)).toMat (X.b2 k).val i j -
                  cMatMul (X.b2 k).val
                    (adjoint2C (real6ToTraceless (u (X.b2 k).fNeg)).toMat) i j)
              else (0 : ℝ)) = fun _ => 0 := by funext u; simp only [hact, ite_false]
          rw [hite]; exact continuous_const
      have hcont_slot : ∀ (k : Fin m₄) (j : Fin 4) i₁ i₂ p₁ p₂,
          Continuous (fun u : Fin n → Fin 6 → ℝ =>
            (actBlock4Slot j (real6ToTraceless (u ((X.b4 k).slotVertex j))).toMat
              (X.b4 k).val i₁ i₂ p₁ p₂).re) ∧
          Continuous (fun u : Fin n → Fin 6 → ℝ =>
            (actBlock4Slot j (real6ToTraceless (u ((X.b4 k).slotVertex j))).toMat
              (X.b4 k).val i₁ i₂ p₁ p₂).im) := by
        intro k j i₁ i₂ p₁ p₂
        let f := (X.b4 k).slotVertex j
        have hM := hcont_T f
        rcases j with ⟨_ | _ | _ | _ | r, hr⟩
        · unfold actBlock4Slot actLeg1
          have p0 := hcont_cprod _ _
            (fun _ => ((X.b4 k).val 0 i₂ p₁ p₂).re)
            (fun _ => ((X.b4 k).val 0 i₂ p₁ p₂).im)
            (hM i₁ 0).1 (hM i₁ 0).2 continuous_const continuous_const
          have p1 := hcont_cprod _ _
            (fun _ => ((X.b4 k).val 1 i₂ p₁ p₂).re)
            (fun _ => ((X.b4 k).val 1 i₂ p₁ p₂).im)
            (hM i₁ 1).1 (hM i₁ 1).2 continuous_const continuous_const
          have hr' : (fun u : Fin n → Fin 6 → ℝ =>
              (∑ p : Fin 2, (real6ToTraceless (u f)).toMat i₁ p * (X.b4 k).val p i₂ p₁ p₂).re) =
              fun u => (((real6ToTraceless (u f)).toMat i₁ 0).re * ((X.b4 k).val 0 i₂ p₁ p₂).re +
                (-1) * (((real6ToTraceless (u f)).toMat i₁ 0).im *
                  ((X.b4 k).val 0 i₂ p₁ p₂).im)) +
                (((real6ToTraceless (u f)).toMat i₁ 1).re * ((X.b4 k).val 1 i₂ p₁ p₂).re +
                (-1) * (((real6ToTraceless (u f)).toMat i₁ 1).im *
                  ((X.b4 k).val 1 i₂ p₁ p₂).im)) := by
            funext u; simp only [Fin.sum_univ_two, Fin.isValue, Complex.add_re, Complex.mul_re]
            ring
          have hi' : (fun u : Fin n → Fin 6 → ℝ =>
              (∑ p : Fin 2, (real6ToTraceless (u f)).toMat i₁ p * (X.b4 k).val p i₂ p₁ p₂).im) =
              fun u => (((real6ToTraceless (u f)).toMat i₁ 0).re * ((X.b4 k).val 0 i₂ p₁ p₂).im +
                ((real6ToTraceless (u f)).toMat i₁ 0).im * ((X.b4 k).val 0 i₂ p₁ p₂).re) +
                (((real6ToTraceless (u f)).toMat i₁ 1).re * ((X.b4 k).val 1 i₂ p₁ p₂).im +
                ((real6ToTraceless (u f)).toMat i₁ 1).im * ((X.b4 k).val 1 i₂ p₁ p₂).re) := by
            funext u; simp only [Fin.sum_univ_two, Fin.isValue, Complex.add_im, Complex.mul_im]
          rw [hr', hi']; exact ⟨p0.1.add p1.1, p0.2.add p1.2⟩
        · unfold actBlock4Slot actLeg2
          have p0 := hcont_cprod _ _
            (fun _ => ((X.b4 k).val i₁ 0 p₁ p₂).re)
            (fun _ => ((X.b4 k).val i₁ 0 p₁ p₂).im)
            (hM i₂ 0).1 (hM i₂ 0).2 continuous_const continuous_const
          have p1 := hcont_cprod _ _
            (fun _ => ((X.b4 k).val i₁ 1 p₁ p₂).re)
            (fun _ => ((X.b4 k).val i₁ 1 p₁ p₂).im)
            (hM i₂ 1).1 (hM i₂ 1).2 continuous_const continuous_const
          have hr' : (fun u : Fin n → Fin 6 → ℝ =>
              (∑ p : Fin 2, (real6ToTraceless (u f)).toMat i₂ p * (X.b4 k).val i₁ p p₁ p₂).re) =
              fun u => (((real6ToTraceless (u f)).toMat i₂ 0).re * ((X.b4 k).val i₁ 0 p₁ p₂).re +
                (-1) * (((real6ToTraceless (u f)).toMat i₂ 0).im *
                  ((X.b4 k).val i₁ 0 p₁ p₂).im)) +
                (((real6ToTraceless (u f)).toMat i₂ 1).re * ((X.b4 k).val i₁ 1 p₁ p₂).re +
                (-1) * (((real6ToTraceless (u f)).toMat i₂ 1).im *
                  ((X.b4 k).val i₁ 1 p₁ p₂).im)) := by
            funext u; simp only [Fin.sum_univ_two, Fin.isValue, Complex.add_re, Complex.mul_re]
            ring
          have hi' : (fun u : Fin n → Fin 6 → ℝ =>
              (∑ p : Fin 2, (real6ToTraceless (u f)).toMat i₂ p * (X.b4 k).val i₁ p p₁ p₂).im) =
              fun u => (((real6ToTraceless (u f)).toMat i₂ 0).re * ((X.b4 k).val i₁ 0 p₁ p₂).im +
                ((real6ToTraceless (u f)).toMat i₂ 0).im * ((X.b4 k).val i₁ 0 p₁ p₂).re) +
                (((real6ToTraceless (u f)).toMat i₂ 1).re * ((X.b4 k).val i₁ 1 p₁ p₂).im +
                ((real6ToTraceless (u f)).toMat i₂ 1).im * ((X.b4 k).val i₁ 1 p₁ p₂).re) := by
            funext u; simp only [Fin.sum_univ_two, Fin.isValue, Complex.add_im, Complex.mul_im]
          rw [hr', hi']; exact ⟨p0.1.add p1.1, p0.2.add p1.2⟩
        · unfold actBlock4Slot actLeg3Conj
          have p0 := hcont_cprod _ _
            (fun _ => ((X.b4 k).val i₁ i₂ 0 p₂).re)
            (fun _ => ((X.b4 k).val i₁ i₂ 0 p₂).im)
            (hM p₁ 0).1 ((continuous_const (y := (-1 : ℝ))).mul (hM p₁ 0).2)
            continuous_const continuous_const
          have p1 := hcont_cprod _ _
            (fun _ => ((X.b4 k).val i₁ i₂ 1 p₂).re)
            (fun _ => ((X.b4 k).val i₁ i₂ 1 p₂).im)
            (hM p₁ 1).1 ((continuous_const (y := (-1 : ℝ))).mul (hM p₁ 1).2)
            continuous_const continuous_const
          have hr' : (fun u : Fin n → Fin 6 → ℝ =>
              (∑ q : Fin 2, starRingEnd ℂ ((real6ToTraceless (u f)).toMat p₁ q) *
                (X.b4 k).val i₁ i₂ q p₂).re) =
              fun u => (((real6ToTraceless (u f)).toMat p₁ 0).re * ((X.b4 k).val i₁ i₂ 0 p₂).re +
                (-1) * (((-1) * ((real6ToTraceless (u f)).toMat p₁ 0).im) *
                  ((X.b4 k).val i₁ i₂ 0 p₂).im)) +
                (((real6ToTraceless (u f)).toMat p₁ 1).re * ((X.b4 k).val i₁ i₂ 1 p₂).re +
                (-1) * (((-1) * ((real6ToTraceless (u f)).toMat p₁ 1).im) *
                  ((X.b4 k).val i₁ i₂ 1 p₂).im)) := by
            funext u; simp only [Fin.sum_univ_two, Fin.isValue, Complex.add_re, Complex.mul_re,
              Complex.conj_re, Complex.conj_im]; ring
          have hi' : (fun u : Fin n → Fin 6 → ℝ =>
              (∑ q : Fin 2, starRingEnd ℂ ((real6ToTraceless (u f)).toMat p₁ q) *
                (X.b4 k).val i₁ i₂ q p₂).im) =
              fun u => (((real6ToTraceless (u f)).toMat p₁ 0).re * ((X.b4 k).val i₁ i₂ 0 p₂).im +
                ((-1) * ((real6ToTraceless (u f)).toMat p₁ 0).im) *
                  ((X.b4 k).val i₁ i₂ 0 p₂).re) +
                (((real6ToTraceless (u f)).toMat p₁ 1).re * ((X.b4 k).val i₁ i₂ 1 p₂).im +
                ((-1) * ((real6ToTraceless (u f)).toMat p₁ 1).im) *
                  ((X.b4 k).val i₁ i₂ 1 p₂).re) := by
            funext u; simp only [Fin.sum_univ_two, Fin.isValue, Complex.add_im, Complex.mul_im,
              Complex.conj_re, Complex.conj_im]; ring
          rw [hr', hi']; exact ⟨p0.1.add p1.1, p0.2.add p1.2⟩
        · unfold actBlock4Slot actLeg4Conj
          have p0 := hcont_cprod _ _
            (fun _ => ((X.b4 k).val i₁ i₂ p₁ 0).re)
            (fun _ => ((X.b4 k).val i₁ i₂ p₁ 0).im)
            (hM p₂ 0).1 ((continuous_const (y := (-1 : ℝ))).mul (hM p₂ 0).2)
            continuous_const continuous_const
          have p1 := hcont_cprod _ _
            (fun _ => ((X.b4 k).val i₁ i₂ p₁ 1).re)
            (fun _ => ((X.b4 k).val i₁ i₂ p₁ 1).im)
            (hM p₂ 1).1 ((continuous_const (y := (-1 : ℝ))).mul (hM p₂ 1).2)
            continuous_const continuous_const
          have hr' : (fun u : Fin n → Fin 6 → ℝ =>
              (∑ q : Fin 2, starRingEnd ℂ ((real6ToTraceless (u f)).toMat p₂ q) *
                (X.b4 k).val i₁ i₂ p₁ q).re) =
              fun u => (((real6ToTraceless (u f)).toMat p₂ 0).re * ((X.b4 k).val i₁ i₂ p₁ 0).re +
                (-1) * (((-1) * ((real6ToTraceless (u f)).toMat p₂ 0).im) *
                  ((X.b4 k).val i₁ i₂ p₁ 0).im)) +
                (((real6ToTraceless (u f)).toMat p₂ 1).re * ((X.b4 k).val i₁ i₂ p₁ 1).re +
                (-1) * (((-1) * ((real6ToTraceless (u f)).toMat p₂ 1).im) *
                  ((X.b4 k).val i₁ i₂ p₁ 1).im)) := by
            funext u; simp only [Fin.sum_univ_two, Fin.isValue, Complex.add_re, Complex.mul_re,
              Complex.conj_re, Complex.conj_im]; ring
          have hi' : (fun u : Fin n → Fin 6 → ℝ =>
              (∑ q : Fin 2, starRingEnd ℂ ((real6ToTraceless (u f)).toMat p₂ q) *
                (X.b4 k).val i₁ i₂ p₁ q).im) =
              fun u => (((real6ToTraceless (u f)).toMat p₂ 0).re * ((X.b4 k).val i₁ i₂ p₁ 0).im +
                ((-1) * ((real6ToTraceless (u f)).toMat p₂ 0).im) *
                  ((X.b4 k).val i₁ i₂ p₁ 0).re) +
                (((real6ToTraceless (u f)).toMat p₂ 1).re * ((X.b4 k).val i₁ i₂ p₁ 1).im +
                ((-1) * ((real6ToTraceless (u f)).toMat p₂ 1).im) *
                  ((X.b4 k).val i₁ i₂ p₁ 1).re) := by
            funext u; simp only [Fin.sum_univ_two, Fin.isValue, Complex.add_im, Complex.mul_im,
              Complex.conj_re, Complex.conj_im]; ring
          rw [hr', hi']; exact ⟨p0.1.add p1.1, p0.2.add p1.2⟩
        · omega
      have hc_b4 : Continuous (fun u : Fin n → Fin 6 → ℝ => ∑ k : Fin m₄, ∑ j₁ : Fin 4,
          ∑ j₂ : Fin 4,
          if j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂) then
            frobSq4 (fun i₁ i₂ p₁ p₂ =>
              actBlock4Slot j₁ (real6ToTraceless (u ((X.b4 k).slotVertex j₁))).toMat
                (X.b4 k).val i₁ i₂ p₁ p₂ -
              actBlock4Slot j₂ (real6ToTraceless (u ((X.b4 k).slotVertex j₂))).toMat
                (X.b4 k).val i₁ i₂ p₁ p₂) else 0) := by
        refine continuous_sum_univ _ (fun k => continuous_sum_univ _ (fun j₁ =>
          continuous_sum_univ _ (fun j₂ => ?_)))
        by_cases hact : j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂)
        · have hite : (fun u : Fin n → Fin 6 → ℝ => if j₁ < j₂ ∧
              S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂) then
              frobSq4 (fun i₁ i₂ p₁ p₂ =>
                actBlock4Slot j₁ (real6ToTraceless (u ((X.b4 k).slotVertex j₁))).toMat
                  (X.b4 k).val i₁ i₂ p₁ p₂ -
                actBlock4Slot j₂ (real6ToTraceless (u ((X.b4 k).slotVertex j₂))).toMat
                  (X.b4 k).val i₁ i₂ p₁ p₂) else 0) =
              fun u => frobSq4 (fun i₁ i₂ p₁ p₂ =>
                actBlock4Slot j₁ (real6ToTraceless (u ((X.b4 k).slotVertex j₁))).toMat
                  (X.b4 k).val i₁ i₂ p₁ p₂ -
                actBlock4Slot j₂ (real6ToTraceless (u ((X.b4 k).slotVertex j₂))).toMat
                  (X.b4 k).val i₁ i₂ p₁ p₂) := by funext u; simp [hact]
          rw [hite]
          unfold frobSq4
          refine continuous_sum_univ _ (fun i₁ => continuous_sum_univ _ (fun i₂ =>
            continuous_sum_univ _ (fun p₁ => continuous_sum_univ _ (fun p₂ => ?_))))
          have hs1 := hcont_slot k j₁ i₁ i₂ p₁ p₂
          have hs2 := hcont_slot k j₂ i₁ i₂ p₁ p₂
          have hr' : (fun u : Fin n → Fin 6 → ℝ => (actBlock4Slot j₁ (real6ToTraceless
                (u ((X.b4 k).slotVertex j₁))).toMat (X.b4 k).val i₁ i₂ p₁ p₂ -
              actBlock4Slot j₂ (real6ToTraceless
                (u ((X.b4 k).slotVertex j₂))).toMat (X.b4 k).val i₁ i₂ p₁ p₂).re) =
              fun u => (actBlock4Slot j₁ (real6ToTraceless (u ((X.b4 k).slotVertex j₁))).toMat
                  (X.b4 k).val i₁ i₂ p₁ p₂).re +
                (-1) * (actBlock4Slot j₂ (real6ToTraceless (u ((X.b4 k).slotVertex j₂))).toMat
                  (X.b4 k).val i₁ i₂ p₁ p₂).re := by funext u; rw [Complex.sub_re]; ring
          have hi' : (fun u : Fin n → Fin 6 → ℝ => (actBlock4Slot j₁ (real6ToTraceless
                (u ((X.b4 k).slotVertex j₁))).toMat (X.b4 k).val i₁ i₂ p₁ p₂ -
              actBlock4Slot j₂ (real6ToTraceless
                (u ((X.b4 k).slotVertex j₂))).toMat (X.b4 k).val i₁ i₂ p₁ p₂).im) =
              fun u => (actBlock4Slot j₁ (real6ToTraceless (u ((X.b4 k).slotVertex j₁))).toMat
                  (X.b4 k).val i₁ i₂ p₁ p₂).im +
                (-1) * (actBlock4Slot j₂ (real6ToTraceless (u ((X.b4 k).slotVertex j₂))).toMat
                  (X.b4 k).val i₁ i₂ p₁ p₂).im := by funext u; rw [Complex.sub_im]; ring
          exact hcont_ns _
            (by rw [hr']; exact hs1.1.add ((continuous_const (y := (-1 : ℝ))).mul hs2.1))
            (by rw [hi']; exact hs1.2.add ((continuous_const (y := (-1 : ℝ))).mul hs2.2))
        · have hite : (fun u : Fin n → Fin 6 → ℝ => if j₁ < j₂ ∧
              S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂) then
              frobSq4 (fun i₁ i₂ p₁ p₂ =>
                actBlock4Slot j₁ (real6ToTraceless (u ((X.b4 k).slotVertex j₁))).toMat
                  (X.b4 k).val i₁ i₂ p₁ p₂ -
                actBlock4Slot j₂ (real6ToTraceless (u ((X.b4 k).slotVertex j₂))).toMat
                  (X.b4 k).val i₁ i₂ p₁ p₂) else (0 : ℝ)) = fun _ => 0 := by
            funext u; simp [hact]
          rw [hite]; exact continuous_const
      exact hc_b2.add hc_b4
    -- On `Sphere`: `resFn u ≥ 0`, and `resFn u = 0 → -qFn u > 0`.
    have hker_pos : ∀ u ∈ Sphere, resFn u = 0 → 0 < -qFn u := by
      intro u hu hres0
      have hker : InKerA S X (fun f => real6ToTraceless (u f)) :=
        (activeResidualSq_eq_zero_iff S X _).mp hres0
      have hnz : ∃ f, S f ∧ real6ToTraceless (u f) ≠ ⟨0, 0, 0⟩ := by
        by_contra h0
        push Not at h0
        have hns0 : normSum u = 0 := by
          unfold normSum
          refine Finset.sum_eq_zero (fun f _ => ?_)
          by_cases hf : S f
          · have hf0 := h0 f hf
            have he0 : ∀ k, u f k = 0 := fun k => by
              have ep := congrArg (fun x => x.p.re) hf0
              have ep' := congrArg (fun x => x.p.im) hf0
              have eb := congrArg (fun x => x.b.re) hf0
              have eb' := congrArg (fun x => x.b.im) hf0
              have ec := congrArg (fun x => x.c.re) hf0
              have ec' := congrArg (fun x => x.c.im) hf0
              unfold real6ToTraceless at ep ep' eb eb' ec ec'
              rcases k with ⟨_ | _ | _ | _ | _ | _ | r, hr⟩
              · exact ep
              · exact ep'
              · exact eb
              · exact eb'
              · exact ec
              · exact ec'
              · omega
            have hite : (if S f then frob6 (u f) else 0) = frob6 (u f) := by simp [hf]
            rw [hite]; unfold frob6
            rw [he0 0, he0 1, he0 2, he0 3, he0 4, he0 5]; norm_num
          · have hite : (if S f then frob6 (u f) else 0) = 0 := by simp [hf]
            rw [hite]
        linarith [hu.2]
      exact neg_pos.mpr (hfail _ hker hnz)
    -- Obtain minimum `q_min` of `-qFn` on compact `Sphere`, and minimum of `resFn` on `{0 ≤ qFn}`:
    obtain ⟨u_q, _, hmin_q⟩ := hSphere_cpt.exists_isMinOn hSphere_ne
      (hcont_qFn.neg).continuousOn
    let qLow : ℝ := -qFn u_q
    let BadSet : Set (Fin n → Fin 6 → ℝ) := Sphere ∩ { u | 0 ≤ qFn u }
    have hBad_cpt : IsCompact BadSet :=
      hSphere_cpt.of_isClosed_subset
        (hSphere_closed.inter (isClosed_le continuous_const hcont_qFn)) Set.inter_subset_left
    have hres_nn : ∀ u, 0 ≤ resFn u := fun u => by
      unfold resFn activeResidualSq
      refine add_nonneg (Finset.sum_nonneg (fun k _ => ?_))
        (Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun j₁ _ =>
          Finset.sum_nonneg (fun j₂ _ => ?_))))
      · split_ifs
        · exact frobSq2C_nonneg _
        · exact le_refl 0
      · split_ifs
        · unfold frobSq4
          exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
            Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
              Complex.normSq_nonneg _))))
        · exact le_refl 0
    have hex_wm : ∃ w m : ℝ, 0 ≤ w ∧ 0 < m ∧ ∀ u ∈ Sphere, m ≤ resFn u - w * qFn u := by
      let Ker : Set (Fin n → Fin 6 → ℝ) := Sphere ∩ { u | resFn u = 0 }
      have hKer_cpt : IsCompact Ker :=
        hSphere_cpt.of_isClosed_subset
          (hSphere_closed.inter (isClosed_eq hcont_resFn continuous_const)) Set.inter_subset_left
      by_cases hker_ne : Ker.Nonempty
      · obtain ⟨u_k, hu_k, hmin_k⟩ :=
          hKer_cpt.exists_isMinOn hker_ne (hcont_qFn.neg).continuousOn
        let m_q : ℝ := -qFn u_k
        have hmq_pos : 0 < m_q := hker_pos u_k hu_k.1 hu_k.2
        let S_pos : Set (Fin n → Fin 6 → ℝ) := Sphere ∩ { u | -qFn u ≤ m_q / 2 }
        have hSpos_cpt : IsCompact S_pos :=
          hSphere_cpt.of_isClosed_subset
            (hSphere_closed.inter (isClosed_le hcont_qFn.neg continuous_const))
            Set.inter_subset_left
        by_cases hspos_ne : S_pos.Nonempty
        · obtain ⟨u_r, hu_r, hmin_r⟩ :=
            hSpos_cpt.exists_isMinOn hspos_ne hcont_resFn.continuousOn
          have hmr_pos : 0 < resFn u_r := by
            rcases lt_or_eq_of_le (hres_nn u_r) with hlt | heq
            · exact hlt
            · exfalso
              have hur_le : -qFn u_r ≤ m_q / 2 := hu_r.2
              have hle_mq : m_q ≤ -qFn u_r := hmin_k ⟨hu_r.1, heq.symm⟩
              linarith [hur_le, hle_mq, hmq_pos]
          have hq_max_le : ∀ u ∈ Sphere, qFn u ≤ qFn u_q := fun u hu => by
            have hle := hmin_q hu
            change -qFn u_q ≤ -qFn u at hle
            linarith
          let M_q : ℝ := |qFn u_q| + 1
          have hMq_pos : 0 < M_q := by unfold M_q; positivity
          let w : ℝ := resFn u_r / (2 * M_q)
          have hw_pos : 0 < w := by unfold w; positivity
          let m : ℝ := min (resFn u_r / 2) (w * m_q / 2)
          have hm_pos : 0 < m := lt_min (by positivity) (by positivity)
          refine ⟨w, m, hw_pos.le, hm_pos, fun u hu => ?_⟩
          by_cases hus : u ∈ S_pos
          · have hr_le : resFn u_r ≤ resFn u := hmin_r hus
            have hq_le : qFn u ≤ M_q :=
              (hq_max_le u hu).trans ((le_abs_self _).trans (by unfold M_q; linarith))
            have hwq : w * qFn u ≤ resFn u_r / 2 := by
              have h1 : w * qFn u ≤ w * M_q := mul_le_mul_of_nonneg_left hq_le hw_pos.le
              have h2 : w * M_q = resFn u_r / 2 := by
                unfold w; field_simp [hMq_pos.ne'] <;> ring
              linarith
            have hm_le : m ≤ resFn u_r / 2 := min_le_left _ _
            linarith
          · have hnot : m_q / 2 < -qFn u := by
              by_contra hle; push Not at hle; exact hus ⟨hu, hle⟩
            have hres0 := hres_nn u
            have hm_le : m ≤ w * m_q / 2 := min_le_right _ _
            have hwq : w * (m_q / 2) ≤ -w * qFn u := by
              have := mul_le_mul_of_nonneg_left hnot.le hw_pos.le
              linarith
            linarith
        · refine ⟨1, m_q / 2, zero_le_one, by positivity, fun u hu => ?_⟩
          have hnot : m_q / 2 < -qFn u := by
            by_contra hle; push Not at hle; exact hspos_ne ⟨u, hu, hle⟩
          linarith [hres_nn u]
      · obtain ⟨u_r, hu_r, hmin_r⟩ :=
          hSphere_cpt.exists_isMinOn hSphere_ne hcont_resFn.continuousOn
        have hmr_pos : 0 < resFn u_r := by
          rcases lt_or_eq_of_le (hres_nn u_r) with hlt | heq
          · exact hlt
          · exfalso; exact hker_ne ⟨u_r, hu_r, heq.symm⟩
        refine ⟨0, resFn u_r, le_refl 0, hmr_pos, fun u hu => ?_⟩
        rw [zero_mul, sub_zero]
        exact hmin_r hu
    obtain ⟨w, m, hw, hm, hwm⟩ := hex_wm
    let δ : ℝ := Real.sqrt (m / 32)
    have hδ_pos : 0 < δ := by unfold δ; exact Real.sqrt_pos.mpr (by positivity)
    refine ⟨w, δ, hw, hδ_pos, ?_⟩
    intro T hT_supp hT_nz
    let N : ℝ := Real.sqrt (∑ f : Fin n, if S f then (T f).frobSq else 0)
    have hN_sq : N ^ 2 = ∑ f : Fin n, if S f then (T f).frobSq else 0 :=
      Real.sq_sqrt (Finset.sum_nonneg (fun f _ => by
        by_cases hf : S f
        · have hite : (if S f then (T f).frobSq else 0) = (T f).frobSq := by simp [hf]
          rw [hite]; exact (T f).frobSq_nonneg
        · have hite : (if S f then (T f).frobSq else 0) = 0 := by simp [hf]
          rw [hite]))
    have hN_pos : 0 < N := by
      rcases hT_nz with ⟨f₀, hf₀, hTf0⟩
      have hfrob_pos : 0 < (T f₀).frobSq := by
        rcases lt_or_eq_of_le (T f₀).frobSq_nonneg with hlt | heq
        · exact hlt
        · exfalso; apply hTf0
          cases htf : T f₀ with | mk p b c =>
          rw [htf] at heq
          unfold Traceless2C.frobSq at heq
          have hp0 : p = 0 := Complex.normSq_eq_zero.mp (by
            linarith [Complex.normSq_nonneg p, Complex.normSq_nonneg b, Complex.normSq_nonneg c])
          have hb0 : b = 0 := Complex.normSq_eq_zero.mp (by
            linarith [Complex.normSq_nonneg p, Complex.normSq_nonneg b, Complex.normSq_nonneg c])
          have hc0 : c = 0 := Complex.normSq_eq_zero.mp (by
            linarith [Complex.normSq_nonneg p, Complex.normSq_nonneg b, Complex.normSq_nonneg c])
          rw [hp0, hb0, hc0]
      have hle : (T f₀).frobSq ≤ ∑ f : Fin n, if S f then (T f).frobSq else 0 := by
        have hs := Finset.single_le_sum
          (f := fun f => if S f then (T f).frobSq else 0) (fun f _ => by
          by_cases hf : S f
          · have hite : (if S f then (T f).frobSq else 0) = (T f).frobSq := by simp [hf]
            rw [hite]; exact (T f).frobSq_nonneg
          · have hite : (if S f then (T f).frobSq else 0) = 0 := by simp [hf]
            rw [hite]) (Finset.mem_univ f₀)
        have hite : (if S f₀ then (T f₀).frobSq else 0) = (T f₀).frobSq := by simp [hf₀]
        rwa [hite] at hs
      unfold N; exact Real.sqrt_pos.mpr (lt_of_lt_of_le hfrob_pos hle)
    let u : Fin n → Fin 6 → ℝ := fun f k => tracelessToReal6 (T f) k / N
    have hu_mem : u ∈ Sphere := by
      refine ⟨fun f hf k => ?_, ?_⟩
      · have hf0 := hT_supp f hf
        unfold u; rw [hf0]
        rcases k with ⟨_ | _ | _ | _ | _ | _ | r, hr⟩
        · simp [tracelessToReal6]
        · simp [tracelessToReal6]
        · simp [tracelessToReal6]
        · simp [tracelessToReal6]
        · simp [tracelessToReal6]
        · simp [tracelessToReal6]
        · omega
      · unfold normSum u
        have hdiv : ∀ f, frob6 (fun k => tracelessToReal6 (T f) k / N) =
            (T f).frobSq / N ^ 2 := fun f => by
          unfold frob6 tracelessToReal6 Traceless2C.frobSq
          simp only [Complex.normSq_apply]
          field_simp [hN_pos.ne']
          ring
        have hterm : ∀ f, (if S f then frob6 (fun k => tracelessToReal6 (T f) k / N) else 0) =
            (if S f then (T f).frobSq else 0) / N ^ 2 := fun f => by
          by_cases hf : S f
          · have hite : (if S f then frob6 (fun k => tracelessToReal6 (T f) k / N) else 0) =
                frob6 (fun k => tracelessToReal6 (T f) k / N) := by simp [hf]
            have hite2 : (if S f then (T f).frobSq else 0) = (T f).frobSq := by simp [hf]
            rw [hite, hite2, hdiv]
          · have hite : (if S f then frob6 (fun k => tracelessToReal6 (T f) k / N) else 0) = 0 := by
              simp [hf]
            have hite2 : (if S f then (T f).frobSq else 0) = 0 := by simp [hf]
            rw [hite, hite2, zero_div]
        rw [Finset.sum_congr rfl (fun f _ => hterm f)]
        have hdiv_sum : (∑ f : Fin n, (if S f then (T f).frobSq else 0) / N ^ 2) =
            (∑ f : Fin n, if S f then (T f).frobSq else 0) / N ^ 2 := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul]
        rw [hdiv_sum, ← hN_sq, div_self (sq_pos_of_pos hN_pos).ne']
    have hhom_T : ∀ f, real6ToTraceless (u f) =
        ⟨(T f).p / (N : ℂ), (T f).b / (N : ℂ), (T f).c / (N : ℂ)⟩ := fun f => by
      unfold real6ToTraceless u tracelessToReal6
      have hdiv : ∀ z : ℂ, (⟨z.re / N, z.im / N⟩ : ℂ) = z / (N : ℂ) := fun z => by
        apply Complex.ext
        · rw [Complex.div_ofReal_re]
        · rw [Complex.div_ofReal_im]
      rw [hdiv, hdiv, hdiv]
    have hhom_res : resFn u = activeResidualSq S X T / N ^ 2 := by
      have hmat_sc : ∀ f i j, (real6ToTraceless (u f)).toMat i j =
          ((1 / N : ℝ) : ℂ) * (T f).toMat i j := by
        intro f i j
        have hinv : ((1 / N : ℝ) : ℂ) = (N : ℂ)⁻¹ := by
          rw [one_div, Complex.ofReal_inv]
        rw [hhom_T f, hinv]
        unfold Traceless2C.toMat mat2C
        rcases fin2_eq_zero_or_one i with rfl | rfl <;>
          rcases fin2_eq_zero_or_one j with rfl | rfl <;>
          ring
      have hslot_sc : ∀ j (f : Fin n) (Z : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) i₁ i₂ p₁ p₂,
          actBlock4Slot j (real6ToTraceless (u f)).toMat Z i₁ i₂ p₁ p₂ =
            ((1 / N : ℝ) : ℂ) * actBlock4Slot j (T f).toMat Z i₁ i₂ p₁ p₂ := by
        intro j f Z i₁ i₂ p₁ p₂
        have hconj_r : starRingEnd ℂ ((1 / N : ℝ) : ℂ) = ((1 / N : ℝ) : ℂ) :=
          Complex.conj_ofReal _
        rcases j with ⟨_ | _ | _ | _ | r, hr⟩
        · unfold actBlock4Slot actLeg1
          simp only [Fin.sum_univ_two, Fin.isValue, hmat_sc]; ring
        · unfold actBlock4Slot actLeg2
          simp only [Fin.sum_univ_two, Fin.isValue, hmat_sc]; ring
        · unfold actBlock4Slot actLeg3Conj
          simp only [Fin.sum_univ_two, Fin.isValue, hmat_sc, map_mul, hconj_r]; ring
        · unfold actBlock4Slot actLeg4Conj
          simp only [Fin.sum_univ_two, Fin.isValue, hmat_sc, map_mul, hconj_r]; ring
        · omega
      have hb2_sc : ∀ k : Fin m₂,
          (if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then
            frobSq2C (fun i j =>
              cMatMul (real6ToTraceless (u (X.b2 k).fPos)).toMat (X.b2 k).val i j -
              cMatMul (X.b2 k).val (adjoint2C (real6ToTraceless (u (X.b2 k).fNeg)).toMat) i j)
          else 0) = (if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then
            frobSq2C (fun i j => cMatMul (T (X.b2 k).fPos).toMat (X.b2 k).val i j -
              cMatMul (X.b2 k).val (adjoint2C (T (X.b2 k).fNeg).toMat) i j) else 0) / N ^ 2 := by
        intro k
        by_cases hact : S (X.b2 k).fPos ∧ S (X.b2 k).fNeg
        · have hi1 : (if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then
              frobSq2C (fun i j =>
                cMatMul (real6ToTraceless (u (X.b2 k).fPos)).toMat (X.b2 k).val i j -
                cMatMul (X.b2 k).val
                  (adjoint2C (real6ToTraceless (u (X.b2 k).fNeg)).toMat) i j) else 0) =
              frobSq2C (fun i j =>
                cMatMul (real6ToTraceless (u (X.b2 k).fPos)).toMat (X.b2 k).val i j -
                cMatMul (X.b2 k).val
                  (adjoint2C (real6ToTraceless (u (X.b2 k).fNeg)).toMat) i j) := by simp [hact]
          have hi2 : (if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then
              frobSq2C (fun i j => cMatMul (T (X.b2 k).fPos).toMat (X.b2 k).val i j -
                cMatMul (X.b2 k).val (adjoint2C (T (X.b2 k).fNeg).toMat) i j) else 0) =
              frobSq2C (fun i j => cMatMul (T (X.b2 k).fPos).toMat (X.b2 k).val i j -
                cMatMul (X.b2 k).val (adjoint2C (T (X.b2 k).fNeg).toMat) i j) := by simp [hact]
          rw [hi1, hi2]
          have hsc : ∀ i j,
              cMatMul (real6ToTraceless (u (X.b2 k).fPos)).toMat (X.b2 k).val i j -
              cMatMul (X.b2 k).val (adjoint2C (real6ToTraceless (u (X.b2 k).fNeg)).toMat) i j =
              ((1 / N : ℝ) : ℂ) * (cMatMul (T (X.b2 k).fPos).toMat (X.b2 k).val i j -
                cMatMul (X.b2 k).val (adjoint2C (T (X.b2 k).fNeg).toMat) i j) := by
            intro i j; unfold cMatMul adjoint2C
            simp only [Fin.sum_univ_two, Fin.isValue, hmat_sc, map_mul, Complex.conj_ofReal]; ring
          unfold frobSq2C
          simp only [hsc, Complex.normSq_mul, Complex.normSq_ofReal]
          field_simp [hN_pos.ne'] <;> ring
        · have hi1 : (if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then
              frobSq2C (fun i j =>
                cMatMul (real6ToTraceless (u (X.b2 k).fPos)).toMat (X.b2 k).val i j -
                cMatMul (X.b2 k).val
                  (adjoint2C (real6ToTraceless (u (X.b2 k).fNeg)).toMat) i j) else 0) = 0 := by
            simp [hact]
          have hi2 : (if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then
              frobSq2C (fun i j => cMatMul (T (X.b2 k).fPos).toMat (X.b2 k).val i j -
                cMatMul (X.b2 k).val (adjoint2C (T (X.b2 k).fNeg).toMat) i j) else 0) = 0 := by
            simp [hact]
          rw [hi1, hi2, zero_div]
      have hb4_sc : ∀ k : Fin m₄, ∀ j₁ j₂ : Fin 4,
          (if j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂) then
            frobSq4 (fun i₁ i₂ p₁ p₂ =>
              actBlock4Slot j₁ (real6ToTraceless (u ((X.b4 k).slotVertex j₁))).toMat
                (X.b4 k).val i₁ i₂ p₁ p₂ -
              actBlock4Slot j₂ (real6ToTraceless (u ((X.b4 k).slotVertex j₂))).toMat
                (X.b4 k).val i₁ i₂ p₁ p₂) else 0) =
          (if j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂) then
            frobSq4 (fun i₁ i₂ p₁ p₂ =>
              actBlock4Slot j₁ (T ((X.b4 k).slotVertex j₁)).toMat (X.b4 k).val i₁ i₂ p₁ p₂ -
              actBlock4Slot j₂ (T ((X.b4 k).slotVertex j₂)).toMat (X.b4 k).val i₁ i₂ p₁ p₂)
          else 0) / N ^ 2 := by
        intro k j₁ j₂
        by_cases hact : j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂)
        · have hi1 : (if j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧
              S ((X.b4 k).slotVertex j₂) then
              frobSq4 (fun i₁ i₂ p₁ p₂ =>
                actBlock4Slot j₁ (real6ToTraceless (u ((X.b4 k).slotVertex j₁))).toMat
                  (X.b4 k).val i₁ i₂ p₁ p₂ -
                actBlock4Slot j₂ (real6ToTraceless (u ((X.b4 k).slotVertex j₂))).toMat
                  (X.b4 k).val i₁ i₂ p₁ p₂) else 0) =
              frobSq4 (fun i₁ i₂ p₁ p₂ =>
                actBlock4Slot j₁ (real6ToTraceless (u ((X.b4 k).slotVertex j₁))).toMat
                  (X.b4 k).val i₁ i₂ p₁ p₂ -
                actBlock4Slot j₂ (real6ToTraceless (u ((X.b4 k).slotVertex j₂))).toMat
                  (X.b4 k).val i₁ i₂ p₁ p₂) := by simp [hact]
          have hi2 : (if j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧
              S ((X.b4 k).slotVertex j₂) then
              frobSq4 (fun i₁ i₂ p₁ p₂ =>
                actBlock4Slot j₁ (T ((X.b4 k).slotVertex j₁)).toMat (X.b4 k).val i₁ i₂ p₁ p₂ -
                actBlock4Slot j₂ (T ((X.b4 k).slotVertex j₂)).toMat (X.b4 k).val i₁ i₂ p₁ p₂)
              else 0) =
              frobSq4 (fun i₁ i₂ p₁ p₂ =>
                actBlock4Slot j₁ (T ((X.b4 k).slotVertex j₁)).toMat (X.b4 k).val i₁ i₂ p₁ p₂ -
                actBlock4Slot j₂ (T ((X.b4 k).slotVertex j₂)).toMat (X.b4 k).val i₁ i₂ p₁ p₂) := by
            simp [hact]
          rw [hi1, hi2]
          have hsc : ∀ i₁ i₂ p₁ p₂,
              actBlock4Slot j₁ (real6ToTraceless (u ((X.b4 k).slotVertex j₁))).toMat
                (X.b4 k).val i₁ i₂ p₁ p₂ -
              actBlock4Slot j₂ (real6ToTraceless (u ((X.b4 k).slotVertex j₂))).toMat
                (X.b4 k).val i₁ i₂ p₁ p₂ =
              ((1 / N : ℝ) : ℂ) *
                (actBlock4Slot j₁ (T ((X.b4 k).slotVertex j₁)).toMat (X.b4 k).val i₁ i₂ p₁ p₂ -
                actBlock4Slot j₂ (T ((X.b4 k).slotVertex j₂)).toMat (X.b4 k).val i₁ i₂ p₁ p₂) := by
            intro i₁ i₂ p₁ p₂; rw [hslot_sc, hslot_sc]; ring
          unfold frobSq4
          simp only [hsc, Complex.normSq_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
          field_simp [hN_pos.ne'] <;> ring
        · have hi1 : (if j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧
              S ((X.b4 k).slotVertex j₂) then _ else (0 : ℝ)) = 0 := by simp [hact]
          have hi2 : (if j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧
              S ((X.b4 k).slotVertex j₂) then _ else (0 : ℝ)) = 0 := by simp [hact]
          rw [hi1, hi2, zero_div]
      unfold resFn activeResidualSq
      rw [Finset.sum_congr rfl (fun k _ => hb2_sc k)]
      have h4_eq : ∑ k : Fin m₄, ∑ j₁ : Fin 4, ∑ j₂ : Fin 4,
          (if j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂) then
            frobSq4 (fun i₁ i₂ p₁ p₂ =>
              actBlock4Slot j₁ (real6ToTraceless (u ((X.b4 k).slotVertex j₁))).toMat
                (X.b4 k).val i₁ i₂ p₁ p₂ -
              actBlock4Slot j₂ (real6ToTraceless (u ((X.b4 k).slotVertex j₂))).toMat
                (X.b4 k).val i₁ i₂ p₁ p₂) else 0) =
          (∑ k : Fin m₄, ∑ j₁ : Fin 4, ∑ j₂ : Fin 4,
            if j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂) then
              frobSq4 (fun i₁ i₂ p₁ p₂ =>
                actBlock4Slot j₁ (T ((X.b4 k).slotVertex j₁)).toMat (X.b4 k).val i₁ i₂ p₁ p₂ -
                actBlock4Slot j₂ (T ((X.b4 k).slotVertex j₂)).toMat (X.b4 k).val i₁ i₂ p₁ p₂)
            else 0) / N ^ 2 := by
        simp only [hb4_sc, div_eq_mul_inv, ← Finset.sum_mul]
      have h2_eq : (∑ k : Fin m₂, (if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then
            frobSq2C (fun i j => cMatMul (T (X.b2 k).fPos).toMat (X.b2 k).val i j -
              cMatMul (X.b2 k).val (adjoint2C (T (X.b2 k).fNeg).toMat) i j) else 0) / N ^ 2) =
          (∑ k : Fin m₂, if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then
            frobSq2C (fun i j => cMatMul (T (X.b2 k).fPos).toMat (X.b2 k).val i j -
              cMatMul (X.b2 k).val (adjoint2C (T (X.b2 k).fNeg).toMat) i j) else 0) / N ^ 2 := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
      rw [h4_eq, h2_eq, add_div]
    have hhom_q : qFn u = (T o).q.re / N ^ 2 := by
      unfold qFn
      rw [hhom_T o]
      unfold Traceless2C.q
      have hrew : ((T o).p / (N : ℂ)) ^ 2 + ((T o).b / (N : ℂ)) * ((T o).c / (N : ℂ)) =
          ((T o).p ^ 2 + (T o).b * (T o).c) / ((N ^ 2 : ℝ) : ℂ) := by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hN_pos.ne'] <;> ring
      rw [hrew, Complex.div_ofReal_re]
    have hwm_u := hwm u hu_mem
    rw [hhom_res, hhom_q] at hwm_u
    have hmul := mul_le_mul_of_nonneg_right hwm_u (sq_nonneg N)
    have hN2_ne : N ^ 2 ≠ 0 := (sq_pos_of_pos hN_pos).ne'
    have hrhs : (activeResidualSq S X T / N ^ 2 - w * ((T o).q.re / N ^ 2)) * N ^ 2 =
        activeResidualSq S X T - w * (T o).q.re := by field_simp [hN2_ne]
    rw [hrhs] at hmul
    have hδ2 : 16 * δ ^ 2 = m / 2 := by
      unfold δ; rw [Real.sq_sqrt (by positivity)]; ring
    rw [hδ2, ← hN_sq]
    linarith [mul_pos hm (sq_pos_of_pos hN_pos)]
/-- Matrix whose columns are two 2-vectors `v⁺` and `v⁻`. -/
def cols2C (v₁ v₂ : Fin 2 → ℂ) : Fin 2 → Fin 2 → ℂ :=
  mat2C (v₁ 0) (v₂ 0) (v₁ 1) (v₂ 1)

/-- Canonical involution `T_f(h)` in basis `(v, w)` satisfying `T(h) v⁺ = v⁺, T(h) v⁻ = -v⁻`,
where `v^±(h) = v ± h^a w` (Equations 70-71). -/
noncomputable def pathInvolution (v w : Fin 2 → ℂ) (ha : ℂ) : Traceless2C :=
  let B := cols2C v w
  let d := det2C B
  let M := mat2C 0 (1 / ha) ha 0
  let Binv := mat2C (B 1 1 / d) (-B 0 1 / d) (-B 1 0 / d) (B 0 0 / d)
  let R := cMatMul B (cMatMul M Binv)
  ⟨R 0 0, R 0 1, R 1 0⟩

lemma pathInvolution_spec (v w : Fin 2 → ℂ) (hdet : det2C (cols2C v w) ≠ 0)
    (h : ℝ) (hh : 0 < h) (a : ℝ) :
    let ha : ℂ := ((h ^ a : ℝ) : ℂ)
    let vp : Fin 2 → ℂ := fun i => v i + ha * w i
    let vm : Fin 2 → ℂ := fun i => v i - ha * w i
    let T := pathInvolution v w ha
    det2C (cols2C vp vm) = -2 * ha * det2C (cols2C v w) ∧
    det2C (cols2C vp vm) ≠ 0 ∧
    T.q = 1 ∧
    mulVec2C T.toMat vp = vp ∧
    mulVec2C T.toMat vm = (fun i => -vm i) := by
  intro ha vp vm T
  have hha_pos : 0 < h ^ a := Real.rpow_pos_of_pos hh a
  have hha_ne : ha ≠ 0 := Complex.ofReal_ne_zero.mpr hha_pos.ne'
  have hdet_pm : det2C (cols2C vp vm) = -2 * ha * det2C (cols2C v w) := by
    unfold det2C cols2C vp vm mat2C; ring
  have hdet_pm_ne : det2C (cols2C vp vm) ≠ 0 := by
    rw [hdet_pm]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hha_ne) hdet
  let B := cols2C v w
  let d := det2C B
  let M := mat2C 0 (1 / ha) ha 0
  let Binv := mat2C (B 1 1 / d) (-B 0 1 / d) (-B 1 0 / d) (B 0 0 / d)
  let R := cMatMul B (cMatMul M Binv)
  have hBBinv : cMatMul B Binv = id2C := by
    have hd_ne : d ≠ 0 := hdet
    rw [mat2C_eq_iff]; unfold cMatMul Binv id2C mat2C
    simp only [Fin.sum_univ_two, Fin.isValue]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc B 0 0 * (B 1 1 / d) + B 0 1 * (-B 1 0 / d)
          = (B 0 0 * B 1 1 - B 0 1 * B 1 0) / d := by ring
        _ = d / d := by unfold d det2C; ring
        _ = 1 := div_self hd_ne
    · calc B 0 0 * (-B 0 1 / d) + B 0 1 * (B 0 0 / d)
          = 0 / d := by ring
        _ = 0 := zero_div _
    · calc B 1 0 * (B 1 1 / d) + B 1 1 * (-B 1 0 / d)
          = 0 / d := by ring
        _ = 0 := zero_div _
    · calc B 1 0 * (-B 0 1 / d) + B 1 1 * (B 0 0 / d)
          = (B 0 0 * B 1 1 - B 0 1 * B 1 0) / d := by ring
        _ = d / d := by unfold d det2C; ring
        _ = 1 := div_self hd_ne
  have hBinvB : cMatMul Binv B = id2C := by
    have hd_ne : d ≠ 0 := hdet
    rw [mat2C_eq_iff]; unfold cMatMul Binv id2C mat2C
    simp only [Fin.sum_univ_two, Fin.isValue]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc (B 1 1 / d) * B 0 0 + (-B 0 1 / d) * B 1 0
          = (B 0 0 * B 1 1 - B 0 1 * B 1 0) / d := by ring
        _ = d / d := by unfold d det2C; ring
        _ = 1 := div_self hd_ne
    · calc (B 1 1 / d) * B 0 1 + (-B 0 1 / d) * B 1 1
          = 0 / d := by ring
        _ = 0 := zero_div _
    · calc (-B 1 0 / d) * B 0 0 + (B 0 0 / d) * B 1 0
          = 0 / d := by ring
        _ = 0 := zero_div _
    · calc (-B 1 0 / d) * B 0 1 + (B 0 0 / d) * B 1 1
          = (B 0 0 * B 1 1 - B 0 1 * B 1 0) / d := by ring
        _ = d / d := by unfold d det2C; ring
        _ = 1 := div_self hd_ne
  have htrR : R 0 0 + R 1 1 = 0 := by
    unfold R cMatMul M Binv mat2C
    simp only [Fin.sum_univ_two, Fin.isValue]; ring
  have hT_eq_R : T.toMat = R := by
    have hTp : T.p = R 0 0 := rfl
    rw [mat2C_eq_iff]
    unfold Traceless2C.toMat mat2C
    dsimp only
    refine ⟨rfl, rfl, rfl, ?_⟩
    rw [hTp]
    linear_combination -htrR
  have hdetM : det2C M = -1 := by
    unfold det2C M mat2C
    rw [zero_mul, zero_sub, one_div, inv_mul_cancel₀ hha_ne]
  have hdetBinv : det2C Binv = 1 / d := by
    have hdet' : B 0 0 * B 1 1 - B 0 1 * B 1 0 ≠ 0 := hdet
    unfold det2C Binv mat2C
    have hmul : B 1 1 / d * (B 0 0 / d) - -B 0 1 / d * (-B 1 0 / d) =
        (B 0 0 * B 1 1 - B 0 1 * B 1 0) / d ^ 2 := by
      ring
    rw [hmul]
    change d / d ^ 2 = 1 / d
    have hd_ne : d ≠ 0 := hdet
    field_simp [hd_ne]
  have hdetR : det2C R = -1 := by
    have hd_ne : d ≠ 0 := hdet
    unfold R
    rw [det2C_mul, det2C_mul, hdetM, hdetBinv]
    change d * (-1 * (1 / d)) = -1
    field_simp [hd_ne]
  have hq : T.q = 1 := by
    have hdt : det2C T.toMat = -T.q := by
      unfold det2C Traceless2C.toMat Traceless2C.q mat2C; ring
    rw [hT_eq_R, hdetR] at hdt
    linear_combination hdt
  have heig : mulVec2C T.toMat vp = vp ∧ mulVec2C T.toMat vm = (fun i => -vm i) := by
    have hmv : ∀ x : Fin 2 → ℂ, mulVec2C B (mulVec2C M (mulVec2C Binv x)) = mulVec2C R x := by
      intro x; funext i; unfold R mulVec2C cMatMul
      simp only [Fin.sum_univ_two, Fin.isValue]; ring
    have hbv : mulVec2C Binv v = fun i => if i = 0 then 1 else 0 := by
      have hd_ne : d ≠ 0 := hdet
      rw [vec2C_eq_iff]; unfold mulVec2C Binv mat2C
      have hi0 : (if (0 : Fin 2) = 0 then (1 : ℂ) else 0) = 1 := by simp
      have hi1 : (if (1 : Fin 2) = 0 then (1 : ℂ) else 0) = 0 := by simp
      rw [hi0, hi1]
      refine ⟨?_, ?_⟩
      · calc (B 1 1 / d) * v 0 + (-B 0 1 / d) * v 1
            = (B 1 1 * B 0 0 - B 0 1 * B 1 0) / d := by unfold B cols2C mat2C; ring
          _ = d / d := by unfold d det2C; ring
          _ = 1 := div_self hd_ne
      · calc (-B 1 0 / d) * v 0 + (B 0 0 / d) * v 1
            = (-B 1 0 * B 0 0 + B 0 0 * B 1 0) / d := by unfold B cols2C mat2C; ring
          _ = 0 / d := by ring
          _ = 0 := zero_div _
    have hbw : mulVec2C Binv w = fun i => if i = 0 then 0 else 1 := by
      have hd_ne : d ≠ 0 := hdet
      rw [vec2C_eq_iff]; unfold mulVec2C Binv mat2C
      have hi0 : (if (0 : Fin 2) = 0 then (0 : ℂ) else 1) = 0 := by simp
      have hi1 : (if (1 : Fin 2) = 0 then (0 : ℂ) else 1) = 1 := by simp
      rw [hi0, hi1]
      refine ⟨?_, ?_⟩
      · calc (B 1 1 / d) * w 0 + (-B 0 1 / d) * w 1
            = (B 1 1 * B 0 1 - B 0 1 * B 1 1) / d := by unfold B cols2C mat2C; ring
          _ = 0 / d := by ring
          _ = 0 := zero_div _
      · calc (-B 1 0 / d) * w 0 + (B 0 0 / d) * w 1
            = (-B 1 0 * B 0 1 + B 0 0 * B 1 1) / d := by unfold B cols2C mat2C; ring
          _ = d / d := by unfold d det2C; ring
          _ = 1 := div_self hd_ne
    have hTv : mulVec2C R v = fun i => ha * w i := by
      rw [← hmv, hbv]
      have hm : mulVec2C M (fun i : Fin 2 => if i = 0 then (1 : ℂ) else 0) =
          fun i => if i = 0 then 0 else ha := by
        rw [vec2C_eq_iff]; unfold mulVec2C M mat2C; dsimp only
        have h0 : (if (0 : Fin 2) = 0 then (1 : ℂ) else 0) = 1 := by simp
        have h1 : (if (1 : Fin 2) = 0 then (1 : ℂ) else 0) = 0 := by simp
        have h0' : (if (0 : Fin 2) = 0 then (0 : ℂ) else ha) = 0 := by simp
        have h1' : (if (1 : Fin 2) = 0 then (0 : ℂ) else ha) = ha := by simp
        rw [h0, h1, h0', h1']; refine ⟨by ring, by ring⟩
      rw [hm]
      rw [vec2C_eq_iff]; unfold mulVec2C B cols2C mat2C; dsimp only
      have h0' : (if (0 : Fin 2) = 0 then (0 : ℂ) else ha) = 0 := by simp
      have h1' : (if (1 : Fin 2) = 0 then (0 : ℂ) else ha) = ha := by simp
      rw [h0', h1']; refine ⟨by ring, by ring⟩
    have hTw : mulVec2C R w = fun i => (1 / ha) * v i := by
      rw [← hmv, hbw]
      have hm : mulVec2C M (fun i : Fin 2 => if i = 0 then (0 : ℂ) else 1) =
          fun i => if i = 0 then 1 / ha else 0 := by
        rw [vec2C_eq_iff]; unfold mulVec2C M mat2C; dsimp only
        have h0 : (if (0 : Fin 2) = 0 then (0 : ℂ) else 1) = 0 := by simp
        have h1 : (if (1 : Fin 2) = 0 then (0 : ℂ) else 1) = 1 := by simp
        have h0' : (if (0 : Fin 2) = 0 then 1 / ha else 0) = 1 / ha := by simp
        have h1' : (if (1 : Fin 2) = 0 then 1 / ha else 0) = 0 := by simp
        rw [h0, h1, h0', h1']; refine ⟨by ring, by ring⟩
      rw [hm]
      rw [vec2C_eq_iff]; unfold mulVec2C B cols2C mat2C; dsimp only
      have h0' : (if (0 : Fin 2) = 0 then 1 / ha else 0) = 1 / ha := by simp
      have h1' : (if (1 : Fin 2) = 0 then 1 / ha else 0) = 0 := by simp
      rw [h0', h1']; refine ⟨by ring, by ring⟩
    rw [hT_eq_R]
    refine ⟨?_, ?_⟩
    · rw [vec2C_eq_iff]
      have h0 : mulVec2C R vp 0 = mulVec2C R v 0 + ha * mulVec2C R w 0 := by
        unfold mulVec2C vp; ring
      have h1 : mulVec2C R vp 1 = mulVec2C R v 1 + ha * mulVec2C R w 1 := by
        unfold mulVec2C vp; ring
      rw [h0, h1, hTv, hTw]
      refine ⟨by unfold vp; field_simp [hha_ne]; ring,
        by unfold vp; field_simp [hha_ne]; ring⟩
    · rw [vec2C_eq_iff]
      have h0 : mulVec2C R vm 0 = mulVec2C R v 0 - ha * mulVec2C R w 0 := by
        unfold mulVec2C vm; ring
      have h1 : mulVec2C R vm 1 = mulVec2C R v 1 - ha * mulVec2C R w 1 := by
        unfold mulVec2C vm; ring
      rw [h0, h1, hTv, hTw]
      refine ⟨by unfold vm; field_simp [hha_ne]; ring,
        by unfold vm; field_simp [hha_ne]; ring⟩
  exact ⟨hdet_pm, hdet_pm_ne, hq, heig.1, heig.2⟩

/-- **Claim I14 (Equations 70-71, Closure Path Approximation `O_X(h)`)**:
Let `b : Fin 4 → Bool` track whether each slot `j ∈ Fin 4` lies in the last removed layer `J`
(with common exponent `a ≥ 1/2`), while slots outside `J` have exponent `a_j ≥ a + 1`.
For `v_j^±(h) = v_j ± h^{a_j} w_j` and the exact two-source block
`X_i(h) = c * (V⁺ + V⁻)/2 + d * (V⁺ - V⁻)/(2 h^a)` (Equation 71),
1. `X_i(h)` is strictly compatible (`InKerA` with `T_j(h) = pathInvolution`) for every `0 < h < 1`.
2. `‖X_i(h) - (c V + d ∑_{j ∈ J} W_j)‖_F ≤ C * h` for all `0 < h ≤ 1`. -/
theorem i14_closure_path_approximation (v w : Fin 4 → Fin 2 → ℂ)
    (c d a : ℂ) (a_exp : Fin 4 → ℝ) (a₀ : ℝ) (J : Fin 4 → Prop) [DecidablePred J]
    (ha0 : 1 / 2 ≤ a₀) (ha_exp : ∀ j, if J j then a_exp j = a₀ else a₀ + 1 ≤ a_exp j)
    (hdet : ∀ j, det2C (cols2C (v j) (w j)) ≠ 0) :
    let _ := a
    let tensorProd : (Fin 4 → Fin 2 → ℂ) → (Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :=
      fun u i₁ i₂ p₁ p₂ =>
        u 0 i₁ * u 1 i₂ * starRingEnd ℂ (u 2 p₁) * starRingEnd ℂ (u 3 p₂)
    let V0 := tensorProd v
    let Wj : Fin 4 → (Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) := fun j =>
      tensorProd (fun k => if k = j then w k else v k)
    let target : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ := fun i₁ i₂ p₁ p₂ =>
      c * V0 i₁ i₂ p₁ p₂ + d * ∑ j : Fin 4, if J j then Wj j i₁ i₂ p₁ p₂ else 0
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      let vp : Fin 4 → Fin 2 → ℂ := fun j i => v j i + ((h ^ a_exp j : ℝ) : ℂ) * w j i
      let vm : Fin 4 → Fin 2 → ℂ := fun j i => v j i - ((h ^ a_exp j : ℝ) : ℂ) * w j i
      let Vp := tensorProd vp
      let Vm := tensorProd vm
      let ha0 : ℂ := ((h ^ a₀ : ℝ) : ℂ)
      let Xh : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ := fun i₁ i₂ p₁ p₂ =>
        c * ((Vp i₁ i₂ p₁ p₂ + Vm i₁ i₂ p₁ p₂) / 2) +
          d * ((Vp i₁ i₂ p₁ p₂ - Vm i₁ i₂ p₁ p₂) / (2 * ha0))
      let Tfn : Fin 4 → Traceless2C := fun j => pathInvolution (v j) (w j) ((h ^ a_exp j : ℝ) : ℂ)
      (∀ j : Fin 4, (Tfn j).q = 1) ∧
      (∀ j₁ j₂ : Fin 4, actBlock4Slot j₁ (Tfn j₁).toMat Xh =
        actBlock4Slot j₂ (Tfn j₂).toMat Xh) ∧
      Real.sqrt (frobSq4 (fun i₁ i₂ p₁ p₂ => Xh i₁ i₂ p₁ p₂ - target i₁ i₂ p₁ p₂)) ≤ C * h := by
  -- Use explicit multilinearity expansion of `Vp ± Vm`:
  -- First prove exact algebraic expansion over `{false, true}^4` (all 16 subset choices):
  -- Even subsets of cardinality `2, 4` have exponent `≥ 2 * a₀ ≥ 1`;
  -- Odd subsets of cardinality `1` outside `J` have `a_j - a₀ ≥ 1`, and cardinality `3` have
  -- `a_{j1}+a_{j2}+a_{j3}-a₀ ≥ 2 * a₀ ≥ 1`.
  intro _ tensorProd V0 Wj target
  have ha_ge : ∀ j, a₀ ≤ a_exp j := fun j => by
    have hj := ha_exp j
    by_cases hJ : J j
    · have hite : (if J j then a_exp j = a₀ else a₀ + 1 ≤ a_exp j) = (a_exp j = a₀) := by
        simp [hJ]
      rw [hite] at hj; linarith
    · have hite : (if J j then a_exp j = a₀ else a₀ + 1 ≤ a_exp j) = (a₀ + 1 ≤ a_exp j) := by
        simp [hJ]
      rw [hite] at hj; linarith
  let W_sub : (Fin 4 → Bool) → (Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) := fun mask =>
    tensorProd (fun j => if mask j then w j else v j)
  let Mnorm : ℝ := (‖c‖ + ‖d‖ + 1) * ∑ mask : Fin 4 → Bool, Real.sqrt (frobSq4 (W_sub mask))
  refine ⟨16 * Mnorm + 1, by
    have hm : 0 ≤ Mnorm := by
      unfold Mnorm
      exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))
    linarith, ?_⟩
  intro h hh0 hh1 vp vm Vp Vm ha0_c Xh Tfn
  have hha0_pos : 0 < h ^ a₀ := Real.rpow_pos_of_pos hh0 a₀
  have hha0_ne : ha0_c ≠ 0 := Complex.ofReal_ne_zero.mpr hha0_pos.ne'
  have hslot_eig : ∀ j : Fin 4, (Tfn j).q = 1 ∧
      actBlock4Slot j (Tfn j).toMat Vp = Vp ∧
      actBlock4Slot j (Tfn j).toMat Vm = fun i₁ i₂ p₁ p₂ => -Vm i₁ i₂ p₁ p₂ := by
    intro j
    refine ⟨(pathInvolution_spec (v j) (w j) (hdet j) h hh0 (a_exp j)).2.2.1, ?_, ?_⟩
    · rcases fin4_eq j with rfl | rfl | rfl | rfl
      · obtain ⟨_, _, _, heigp, _⟩ := pathInvolution_spec (v 0) (w 0) (hdet 0) h hh0 (a_exp 0)
        funext i₁ i₂ p₁ p₂; unfold actBlock4Slot actLeg1 Vp tensorProd Tfn vp
        have hp := congrFun heigp i₁; unfold mulVec2C at hp
        simp only [Fin.sum_univ_two, Fin.isValue] at hp ⊢
        calc
          ((pathInvolution (v 0) (w 0) ↑(h ^ a_exp 0)).toMat i₁ 0 *
                ((v 0 0 + ↑(h ^ a_exp 0) * w 0 0) * (v 1 i₂ + ↑(h ^ a_exp 1) * w 1 i₂) *
                  starRingEnd ℂ (v 2 p₁ + ↑(h ^ a_exp 2) * w 2 p₁) *
                  starRingEnd ℂ (v 3 p₂ + ↑(h ^ a_exp 3) * w 3 p₂)) +
              (pathInvolution (v 0) (w 0) ↑(h ^ a_exp 0)).toMat i₁ 1 *
                ((v 0 1 + ↑(h ^ a_exp 0) * w 0 1) * (v 1 i₂ + ↑(h ^ a_exp 1) * w 1 i₂) *
                  starRingEnd ℂ (v 2 p₁ + ↑(h ^ a_exp 2) * w 2 p₁) *
                  starRingEnd ℂ (v 3 p₂ + ↑(h ^ a_exp 3) * w 3 p₂)))
              = ((pathInvolution (v 0) (w 0) ↑(h ^ a_exp 0)).toMat i₁ 0 *
                    (v 0 0 + ↑(h ^ a_exp 0) * w 0 0) +
                  (pathInvolution (v 0) (w 0) ↑(h ^ a_exp 0)).toMat i₁ 1 *
                    (v 0 1 + ↑(h ^ a_exp 0) * w 0 1)) *
                  ((v 1 i₂ + ↑(h ^ a_exp 1) * w 1 i₂) *
                    starRingEnd ℂ (v 2 p₁ + ↑(h ^ a_exp 2) * w 2 p₁) *
                    starRingEnd ℂ (v 3 p₂ + ↑(h ^ a_exp 3) * w 3 p₂)) := by ring
          _ = (v 0 i₁ + ↑(h ^ a_exp 0) * w 0 i₁) *
                ((v 1 i₂ + ↑(h ^ a_exp 1) * w 1 i₂) *
                  starRingEnd ℂ (v 2 p₁ + ↑(h ^ a_exp 2) * w 2 p₁) *
                  starRingEnd ℂ (v 3 p₂ + ↑(h ^ a_exp 3) * w 3 p₂)) := by rw [hp]
          _ = (v 0 i₁ + ↑(h ^ a_exp 0) * w 0 i₁) * (v 1 i₂ + ↑(h ^ a_exp 1) * w 1 i₂) *
                starRingEnd ℂ (v 2 p₁ + ↑(h ^ a_exp 2) * w 2 p₁) *
                starRingEnd ℂ (v 3 p₂ + ↑(h ^ a_exp 3) * w 3 p₂) := by ring
      · obtain ⟨_, _, _, heigp, _⟩ := pathInvolution_spec (v 1) (w 1) (hdet 1) h hh0 (a_exp 1)
        funext i₁ i₂ p₁ p₂; unfold actBlock4Slot actLeg2 Vp tensorProd Tfn vp
        have hp := congrFun heigp i₂; unfold mulVec2C at hp
        simp only [Fin.sum_univ_two, Fin.isValue] at hp ⊢
        calc
          ((pathInvolution (v 1) (w 1) ↑(h ^ a_exp 1)).toMat i₂ 0 *
                ((v 0 i₁ + ↑(h ^ a_exp 0) * w 0 i₁) * (v 1 0 + ↑(h ^ a_exp 1) * w 1 0) *
                  starRingEnd ℂ (v 2 p₁ + ↑(h ^ a_exp 2) * w 2 p₁) *
                  starRingEnd ℂ (v 3 p₂ + ↑(h ^ a_exp 3) * w 3 p₂)) +
              (pathInvolution (v 1) (w 1) ↑(h ^ a_exp 1)).toMat i₂ 1 *
                ((v 0 i₁ + ↑(h ^ a_exp 0) * w 0 i₁) * (v 1 1 + ↑(h ^ a_exp 1) * w 1 1) *
                  starRingEnd ℂ (v 2 p₁ + ↑(h ^ a_exp 2) * w 2 p₁) *
                  starRingEnd ℂ (v 3 p₂ + ↑(h ^ a_exp 3) * w 3 p₂)))
              = ((pathInvolution (v 1) (w 1) ↑(h ^ a_exp 1)).toMat i₂ 0 *
                    (v 1 0 + ↑(h ^ a_exp 1) * w 1 0) +
                  (pathInvolution (v 1) (w 1) ↑(h ^ a_exp 1)).toMat i₂ 1 *
                    (v 1 1 + ↑(h ^ a_exp 1) * w 1 1)) *
                  ((v 0 i₁ + ↑(h ^ a_exp 0) * w 0 i₁) *
                    starRingEnd ℂ (v 2 p₁ + ↑(h ^ a_exp 2) * w 2 p₁) *
                    starRingEnd ℂ (v 3 p₂ + ↑(h ^ a_exp 3) * w 3 p₂)) := by ring
          _ = (v 1 i₂ + ↑(h ^ a_exp 1) * w 1 i₂) *
                ((v 0 i₁ + ↑(h ^ a_exp 0) * w 0 i₁) *
                  starRingEnd ℂ (v 2 p₁ + ↑(h ^ a_exp 2) * w 2 p₁) *
                  starRingEnd ℂ (v 3 p₂ + ↑(h ^ a_exp 3) * w 3 p₂)) := by rw [hp]
          _ = (v 0 i₁ + ↑(h ^ a_exp 0) * w 0 i₁) * (v 1 i₂ + ↑(h ^ a_exp 1) * w 1 i₂) *
                starRingEnd ℂ (v 2 p₁ + ↑(h ^ a_exp 2) * w 2 p₁) *
                starRingEnd ℂ (v 3 p₂ + ↑(h ^ a_exp 3) * w 3 p₂) := by ring
      · obtain ⟨_, _, _, heigp, _⟩ := pathInvolution_spec (v 2) (w 2) (hdet 2) h hh0 (a_exp 2)
        funext i₁ i₂ p₁ p₂; unfold actBlock4Slot actLeg3Conj Vp tensorProd Tfn vp
        have hp := congrArg (starRingEnd ℂ) (congrFun heigp p₁)
        unfold mulVec2C at hp
        simp only [Fin.sum_univ_two, Fin.isValue, map_add, map_mul] at hp ⊢
        calc
          (starRingEnd ℂ ((pathInvolution (v 2) (w 2) ↑(h ^ a_exp 2)).toMat p₁ 0) *
                ((v 0 i₁ + ↑(h ^ a_exp 0) * w 0 i₁) * (v 1 i₂ + ↑(h ^ a_exp 1) * w 1 i₂) *
                  (starRingEnd ℂ (v 2 0) +
                    starRingEnd ℂ ↑(h ^ a_exp 2) * starRingEnd ℂ (w 2 0)) *
                  (starRingEnd ℂ (v 3 p₂) +
                    starRingEnd ℂ ↑(h ^ a_exp 3) * starRingEnd ℂ (w 3 p₂))) +
              starRingEnd ℂ ((pathInvolution (v 2) (w 2) ↑(h ^ a_exp 2)).toMat p₁ 1) *
                ((v 0 i₁ + ↑(h ^ a_exp 0) * w 0 i₁) * (v 1 i₂ + ↑(h ^ a_exp 1) * w 1 i₂) *
                  (starRingEnd ℂ (v 2 1) +
                    starRingEnd ℂ ↑(h ^ a_exp 2) * starRingEnd ℂ (w 2 1)) *
                  (starRingEnd ℂ (v 3 p₂) +
                    starRingEnd ℂ ↑(h ^ a_exp 3) * starRingEnd ℂ (w 3 p₂))))
              = (starRingEnd ℂ ((pathInvolution (v 2) (w 2) ↑(h ^ a_exp 2)).toMat p₁ 0) *
                    (starRingEnd ℂ (v 2 0) +
                      starRingEnd ℂ ↑(h ^ a_exp 2) * starRingEnd ℂ (w 2 0)) +
                  starRingEnd ℂ ((pathInvolution (v 2) (w 2) ↑(h ^ a_exp 2)).toMat p₁ 1) *
                    (starRingEnd ℂ (v 2 1) +
                      starRingEnd ℂ ↑(h ^ a_exp 2) * starRingEnd ℂ (w 2 1))) *
                  ((v 0 i₁ + ↑(h ^ a_exp 0) * w 0 i₁) * (v 1 i₂ + ↑(h ^ a_exp 1) * w 1 i₂) *
                    (starRingEnd ℂ (v 3 p₂) +
                      starRingEnd ℂ ↑(h ^ a_exp 3) * starRingEnd ℂ (w 3 p₂))) := by ring
          _ = (starRingEnd ℂ (v 2 p₁) + starRingEnd ℂ ↑(h ^ a_exp 2) * starRingEnd ℂ (w 2 p₁)) *
                ((v 0 i₁ + ↑(h ^ a_exp 0) * w 0 i₁) * (v 1 i₂ + ↑(h ^ a_exp 1) * w 1 i₂) *
                  (starRingEnd ℂ (v 3 p₂) +
                    starRingEnd ℂ ↑(h ^ a_exp 3) * starRingEnd ℂ (w 3 p₂))) := by rw [hp]
          _ = (v 0 i₁ + ↑(h ^ a_exp 0) * w 0 i₁) * (v 1 i₂ + ↑(h ^ a_exp 1) * w 1 i₂) *
                (starRingEnd ℂ (v 2 p₁) + starRingEnd ℂ ↑(h ^ a_exp 2) * starRingEnd ℂ (w 2 p₁)) *
                (starRingEnd ℂ (v 3 p₂) +
                  starRingEnd ℂ ↑(h ^ a_exp 3) * starRingEnd ℂ (w 3 p₂)) := by ring
      · obtain ⟨_, _, _, heigp, _⟩ := pathInvolution_spec (v 3) (w 3) (hdet 3) h hh0 (a_exp 3)
        funext i₁ i₂ p₁ p₂; unfold actBlock4Slot actLeg4Conj Vp tensorProd Tfn vp
        have hp := congrArg (starRingEnd ℂ) (congrFun heigp p₂)
        unfold mulVec2C at hp
        simp only [Fin.sum_univ_two, Fin.isValue, map_add, map_mul] at hp ⊢
        calc
          (starRingEnd ℂ ((pathInvolution (v 3) (w 3) ↑(h ^ a_exp 3)).toMat p₂ 0) *
                ((v 0 i₁ + ↑(h ^ a_exp 0) * w 0 i₁) * (v 1 i₂ + ↑(h ^ a_exp 1) * w 1 i₂) *
                  (starRingEnd ℂ (v 2 p₁) +
                    starRingEnd ℂ ↑(h ^ a_exp 2) * starRingEnd ℂ (w 2 p₁)) *
                  (starRingEnd ℂ (v 3 0) +
                    starRingEnd ℂ ↑(h ^ a_exp 3) * starRingEnd ℂ (w 3 0))) +
              starRingEnd ℂ ((pathInvolution (v 3) (w 3) ↑(h ^ a_exp 3)).toMat p₂ 1) *
                ((v 0 i₁ + ↑(h ^ a_exp 0) * w 0 i₁) * (v 1 i₂ + ↑(h ^ a_exp 1) * w 1 i₂) *
                  (starRingEnd ℂ (v 2 p₁) +
                    starRingEnd ℂ ↑(h ^ a_exp 2) * starRingEnd ℂ (w 2 p₁)) *
                  (starRingEnd ℂ (v 3 1) +
                    starRingEnd ℂ ↑(h ^ a_exp 3) * starRingEnd ℂ (w 3 1))))
              = (starRingEnd ℂ ((pathInvolution (v 3) (w 3) ↑(h ^ a_exp 3)).toMat p₂ 0) *
                    (starRingEnd ℂ (v 3 0) +
                      starRingEnd ℂ ↑(h ^ a_exp 3) * starRingEnd ℂ (w 3 0)) +
                  starRingEnd ℂ ((pathInvolution (v 3) (w 3) ↑(h ^ a_exp 3)).toMat p₂ 1) *
                    (starRingEnd ℂ (v 3 1) +
                      starRingEnd ℂ ↑(h ^ a_exp 3) * starRingEnd ℂ (w 3 1))) *
                  ((v 0 i₁ + ↑(h ^ a_exp 0) * w 0 i₁) * (v 1 i₂ + ↑(h ^ a_exp 1) * w 1 i₂) *
                    (starRingEnd ℂ (v 2 p₁) +
                      starRingEnd ℂ ↑(h ^ a_exp 2) * starRingEnd ℂ (w 2 p₁))) := by ring
          _ = (starRingEnd ℂ (v 3 p₂) + starRingEnd ℂ ↑(h ^ a_exp 3) * starRingEnd ℂ (w 3 p₂)) *
                ((v 0 i₁ + ↑(h ^ a_exp 0) * w 0 i₁) * (v 1 i₂ + ↑(h ^ a_exp 1) * w 1 i₂) *
                  (starRingEnd ℂ (v 2 p₁) +
                    starRingEnd ℂ ↑(h ^ a_exp 2) * starRingEnd ℂ (w 2 p₁))) := by rw [hp]
          _ = (v 0 i₁ + ↑(h ^ a_exp 0) * w 0 i₁) * (v 1 i₂ + ↑(h ^ a_exp 1) * w 1 i₂) *
                (starRingEnd ℂ (v 2 p₁) + starRingEnd ℂ ↑(h ^ a_exp 2) * starRingEnd ℂ (w 2 p₁)) *
                (starRingEnd ℂ (v 3 p₂) +
                  starRingEnd ℂ ↑(h ^ a_exp 3) * starRingEnd ℂ (w 3 p₂)) := by ring
    · rcases fin4_eq j with rfl | rfl | rfl | rfl
      · obtain ⟨_, _, _, _, heigm⟩ := pathInvolution_spec (v 0) (w 0) (hdet 0) h hh0 (a_exp 0)
        funext i₁ i₂ p₁ p₂; unfold actBlock4Slot actLeg1 Vm tensorProd Tfn vm
        have hm := congrFun heigm i₁; unfold mulVec2C at hm
        simp only [Fin.sum_univ_two, Fin.isValue] at hm ⊢
        calc
          ((pathInvolution (v 0) (w 0) ↑(h ^ a_exp 0)).toMat i₁ 0 *
                ((v 0 0 - ↑(h ^ a_exp 0) * w 0 0) * (v 1 i₂ - ↑(h ^ a_exp 1) * w 1 i₂) *
                  starRingEnd ℂ (v 2 p₁ - ↑(h ^ a_exp 2) * w 2 p₁) *
                  starRingEnd ℂ (v 3 p₂ - ↑(h ^ a_exp 3) * w 3 p₂)) +
              (pathInvolution (v 0) (w 0) ↑(h ^ a_exp 0)).toMat i₁ 1 *
                ((v 0 1 - ↑(h ^ a_exp 0) * w 0 1) * (v 1 i₂ - ↑(h ^ a_exp 1) * w 1 i₂) *
                  starRingEnd ℂ (v 2 p₁ - ↑(h ^ a_exp 2) * w 2 p₁) *
                  starRingEnd ℂ (v 3 p₂ - ↑(h ^ a_exp 3) * w 3 p₂)))
              = ((pathInvolution (v 0) (w 0) ↑(h ^ a_exp 0)).toMat i₁ 0 *
                    (v 0 0 - ↑(h ^ a_exp 0) * w 0 0) +
                  (pathInvolution (v 0) (w 0) ↑(h ^ a_exp 0)).toMat i₁ 1 *
                    (v 0 1 - ↑(h ^ a_exp 0) * w 0 1)) *
                  ((v 1 i₂ - ↑(h ^ a_exp 1) * w 1 i₂) *
                    starRingEnd ℂ (v 2 p₁ - ↑(h ^ a_exp 2) * w 2 p₁) *
                    starRingEnd ℂ (v 3 p₂ - ↑(h ^ a_exp 3) * w 3 p₂)) := by ring
          _ = -(v 0 i₁ - ↑(h ^ a_exp 0) * w 0 i₁) *
                ((v 1 i₂ - ↑(h ^ a_exp 1) * w 1 i₂) *
                  starRingEnd ℂ (v 2 p₁ - ↑(h ^ a_exp 2) * w 2 p₁) *
                  starRingEnd ℂ (v 3 p₂ - ↑(h ^ a_exp 3) * w 3 p₂)) := by rw [hm]
          _ = -((v 0 i₁ - ↑(h ^ a_exp 0) * w 0 i₁) * (v 1 i₂ - ↑(h ^ a_exp 1) * w 1 i₂) *
                starRingEnd ℂ (v 2 p₁ - ↑(h ^ a_exp 2) * w 2 p₁) *
                starRingEnd ℂ (v 3 p₂ - ↑(h ^ a_exp 3) * w 3 p₂)) := by ring
      · obtain ⟨_, _, _, _, heigm⟩ := pathInvolution_spec (v 1) (w 1) (hdet 1) h hh0 (a_exp 1)
        funext i₁ i₂ p₁ p₂; unfold actBlock4Slot actLeg2 Vm tensorProd Tfn vm
        have hm := congrFun heigm i₂; unfold mulVec2C at hm
        simp only [Fin.sum_univ_two, Fin.isValue] at hm ⊢
        calc
          ((pathInvolution (v 1) (w 1) ↑(h ^ a_exp 1)).toMat i₂ 0 *
                ((v 0 i₁ - ↑(h ^ a_exp 0) * w 0 i₁) * (v 1 0 - ↑(h ^ a_exp 1) * w 1 0) *
                  starRingEnd ℂ (v 2 p₁ - ↑(h ^ a_exp 2) * w 2 p₁) *
                  starRingEnd ℂ (v 3 p₂ - ↑(h ^ a_exp 3) * w 3 p₂)) +
              (pathInvolution (v 1) (w 1) ↑(h ^ a_exp 1)).toMat i₂ 1 *
                ((v 0 i₁ - ↑(h ^ a_exp 0) * w 0 i₁) * (v 1 1 - ↑(h ^ a_exp 1) * w 1 1) *
                  starRingEnd ℂ (v 2 p₁ - ↑(h ^ a_exp 2) * w 2 p₁) *
                  starRingEnd ℂ (v 3 p₂ - ↑(h ^ a_exp 3) * w 3 p₂)))
              = ((pathInvolution (v 1) (w 1) ↑(h ^ a_exp 1)).toMat i₂ 0 *
                    (v 1 0 - ↑(h ^ a_exp 1) * w 1 0) +
                  (pathInvolution (v 1) (w 1) ↑(h ^ a_exp 1)).toMat i₂ 1 *
                    (v 1 1 - ↑(h ^ a_exp 1) * w 1 1)) *
                  ((v 0 i₁ - ↑(h ^ a_exp 0) * w 0 i₁) *
                    starRingEnd ℂ (v 2 p₁ - ↑(h ^ a_exp 2) * w 2 p₁) *
                    starRingEnd ℂ (v 3 p₂ - ↑(h ^ a_exp 3) * w 3 p₂)) := by ring
          _ = -(v 1 i₂ - ↑(h ^ a_exp 1) * w 1 i₂) *
                ((v 0 i₁ - ↑(h ^ a_exp 0) * w 0 i₁) *
                  starRingEnd ℂ (v 2 p₁ - ↑(h ^ a_exp 2) * w 2 p₁) *
                  starRingEnd ℂ (v 3 p₂ - ↑(h ^ a_exp 3) * w 3 p₂)) := by rw [hm]
          _ = -((v 0 i₁ - ↑(h ^ a_exp 0) * w 0 i₁) * (v 1 i₂ - ↑(h ^ a_exp 1) * w 1 i₂) *
                starRingEnd ℂ (v 2 p₁ - ↑(h ^ a_exp 2) * w 2 p₁) *
                starRingEnd ℂ (v 3 p₂ - ↑(h ^ a_exp 3) * w 3 p₂)) := by ring
      · obtain ⟨_, _, _, _, heigm⟩ := pathInvolution_spec (v 2) (w 2) (hdet 2) h hh0 (a_exp 2)
        funext i₁ i₂ p₁ p₂; unfold actBlock4Slot actLeg3Conj Vm tensorProd Tfn vm
        have hm := congrArg (starRingEnd ℂ) (congrFun heigm p₁)
        unfold mulVec2C at hm
        simp only [Fin.sum_univ_two, Fin.isValue, map_add, map_sub, map_mul, map_neg] at hm ⊢
        calc
          (starRingEnd ℂ ((pathInvolution (v 2) (w 2) ↑(h ^ a_exp 2)).toMat p₁ 0) *
                ((v 0 i₁ - ↑(h ^ a_exp 0) * w 0 i₁) * (v 1 i₂ - ↑(h ^ a_exp 1) * w 1 i₂) *
                  (starRingEnd ℂ (v 2 0) -
                    starRingEnd ℂ ↑(h ^ a_exp 2) * starRingEnd ℂ (w 2 0)) *
                  (starRingEnd ℂ (v 3 p₂) -
                    starRingEnd ℂ ↑(h ^ a_exp 3) * starRingEnd ℂ (w 3 p₂))) +
              starRingEnd ℂ ((pathInvolution (v 2) (w 2) ↑(h ^ a_exp 2)).toMat p₁ 1) *
                ((v 0 i₁ - ↑(h ^ a_exp 0) * w 0 i₁) * (v 1 i₂ - ↑(h ^ a_exp 1) * w 1 i₂) *
                  (starRingEnd ℂ (v 2 1) -
                    starRingEnd ℂ ↑(h ^ a_exp 2) * starRingEnd ℂ (w 2 1)) *
                  (starRingEnd ℂ (v 3 p₂) -
                    starRingEnd ℂ ↑(h ^ a_exp 3) * starRingEnd ℂ (w 3 p₂))))
              = (starRingEnd ℂ ((pathInvolution (v 2) (w 2) ↑(h ^ a_exp 2)).toMat p₁ 0) *
                    (starRingEnd ℂ (v 2 0) -
                      starRingEnd ℂ ↑(h ^ a_exp 2) * starRingEnd ℂ (w 2 0)) +
                  starRingEnd ℂ ((pathInvolution (v 2) (w 2) ↑(h ^ a_exp 2)).toMat p₁ 1) *
                    (starRingEnd ℂ (v 2 1) -
                      starRingEnd ℂ ↑(h ^ a_exp 2) * starRingEnd ℂ (w 2 1))) *
                  ((v 0 i₁ - ↑(h ^ a_exp 0) * w 0 i₁) * (v 1 i₂ - ↑(h ^ a_exp 1) * w 1 i₂) *
                    (starRingEnd ℂ (v 3 p₂) -
                      starRingEnd ℂ ↑(h ^ a_exp 3) * starRingEnd ℂ (w 3 p₂))) := by ring
          _ = -(starRingEnd ℂ (v 2 p₁) - starRingEnd ℂ ↑(h ^ a_exp 2) * starRingEnd ℂ (w 2 p₁)) *
                ((v 0 i₁ - ↑(h ^ a_exp 0) * w 0 i₁) * (v 1 i₂ - ↑(h ^ a_exp 1) * w 1 i₂) *
                  (starRingEnd ℂ (v 3 p₂) -
                    starRingEnd ℂ ↑(h ^ a_exp 3) * starRingEnd ℂ (w 3 p₂))) := by rw [hm]
          _ = -((v 0 i₁ - ↑(h ^ a_exp 0) * w 0 i₁) * (v 1 i₂ - ↑(h ^ a_exp 1) * w 1 i₂) *
                (starRingEnd ℂ (v 2 p₁) - starRingEnd ℂ ↑(h ^ a_exp 2) * starRingEnd ℂ (w 2 p₁)) *
                (starRingEnd ℂ (v 3 p₂) -
                  starRingEnd ℂ ↑(h ^ a_exp 3) * starRingEnd ℂ (w 3 p₂))) := by ring
      · obtain ⟨_, _, _, _, heigm⟩ := pathInvolution_spec (v 3) (w 3) (hdet 3) h hh0 (a_exp 3)
        funext i₁ i₂ p₁ p₂; unfold actBlock4Slot actLeg4Conj Vm tensorProd Tfn vm
        have hm := congrArg (starRingEnd ℂ) (congrFun heigm p₂)
        unfold mulVec2C at hm
        simp only [Fin.sum_univ_two, Fin.isValue, map_add, map_sub, map_mul, map_neg] at hm ⊢
        calc
          (starRingEnd ℂ ((pathInvolution (v 3) (w 3) ↑(h ^ a_exp 3)).toMat p₂ 0) *
                ((v 0 i₁ - ↑(h ^ a_exp 0) * w 0 i₁) * (v 1 i₂ - ↑(h ^ a_exp 1) * w 1 i₂) *
                  (starRingEnd ℂ (v 2 p₁) -
                    starRingEnd ℂ ↑(h ^ a_exp 2) * starRingEnd ℂ (w 2 p₁)) *
                  (starRingEnd ℂ (v 3 0) -
                    starRingEnd ℂ ↑(h ^ a_exp 3) * starRingEnd ℂ (w 3 0))) +
              starRingEnd ℂ ((pathInvolution (v 3) (w 3) ↑(h ^ a_exp 3)).toMat p₂ 1) *
                ((v 0 i₁ - ↑(h ^ a_exp 0) * w 0 i₁) * (v 1 i₂ - ↑(h ^ a_exp 1) * w 1 i₂) *
                  (starRingEnd ℂ (v 2 p₁) -
                    starRingEnd ℂ ↑(h ^ a_exp 2) * starRingEnd ℂ (w 2 p₁)) *
                  (starRingEnd ℂ (v 3 1) -
                    starRingEnd ℂ ↑(h ^ a_exp 3) * starRingEnd ℂ (w 3 1))))
              = (starRingEnd ℂ ((pathInvolution (v 3) (w 3) ↑(h ^ a_exp 3)).toMat p₂ 0) *
                    (starRingEnd ℂ (v 3 0) -
                      starRingEnd ℂ ↑(h ^ a_exp 3) * starRingEnd ℂ (w 3 0)) +
                  starRingEnd ℂ ((pathInvolution (v 3) (w 3) ↑(h ^ a_exp 3)).toMat p₂ 1) *
                    (starRingEnd ℂ (v 3 1) -
                      starRingEnd ℂ ↑(h ^ a_exp 3) * starRingEnd ℂ (w 3 1))) *
                  ((v 0 i₁ - ↑(h ^ a_exp 0) * w 0 i₁) * (v 1 i₂ - ↑(h ^ a_exp 1) * w 1 i₂) *
                    (starRingEnd ℂ (v 2 p₁) -
                      starRingEnd ℂ ↑(h ^ a_exp 2) * starRingEnd ℂ (w 2 p₁))) := by ring
          _ = -(starRingEnd ℂ (v 3 p₂) - starRingEnd ℂ ↑(h ^ a_exp 3) * starRingEnd ℂ (w 3 p₂)) *
                ((v 0 i₁ - ↑(h ^ a_exp 0) * w 0 i₁) * (v 1 i₂ - ↑(h ^ a_exp 1) * w 1 i₂) *
                  (starRingEnd ℂ (v 2 p₁) -
                    starRingEnd ℂ ↑(h ^ a_exp 2) * starRingEnd ℂ (w 2 p₁))) := by rw [hm]
          _ = -((v 0 i₁ - ↑(h ^ a_exp 0) * w 0 i₁) * (v 1 i₂ - ↑(h ^ a_exp 1) * w 1 i₂) *
                (starRingEnd ℂ (v 2 p₁) - starRingEnd ℂ ↑(h ^ a_exp 2) * starRingEnd ℂ (w 2 p₁)) *
                (starRingEnd ℂ (v 3 p₂) -
                  starRingEnd ℂ ↑(h ^ a_exp 3) * starRingEnd ℂ (w 3 p₂))) := by ring
  refine ⟨fun j => (hslot_eig j).1, ?_, ?_⟩
  · intro j₁ j₂
    have hact_j : ∀ j : Fin 4, actBlock4Slot j (Tfn j).toMat Xh =
        fun i₁ i₂ p₁ p₂ =>
          c * ((Vp i₁ i₂ p₁ p₂ - Vm i₁ i₂ p₁ p₂) / 2) +
          d * ((Vp i₁ i₂ p₁ p₂ + Vm i₁ i₂ p₁ p₂) / (2 * ha0_c)) := by
      intro j
      obtain ⟨_, hp, hm⟩ := hslot_eig j
      funext i₁ i₂ p₁ p₂
      have hp_ij := congrFun (congrFun (congrFun (congrFun hp i₁) i₂) p₁) p₂
      have hm_ij := congrFun (congrFun (congrFun (congrFun hm i₁) i₂) p₁) p₂
      have hlin : actBlock4Slot j (Tfn j).toMat Xh i₁ i₂ p₁ p₂ =
          (c / 2 + d / (2 * ha0_c)) * actBlock4Slot j (Tfn j).toMat Vp i₁ i₂ p₁ p₂ +
          (c / 2 - d / (2 * ha0_c)) * actBlock4Slot j (Tfn j).toMat Vm i₁ i₂ p₁ p₂ := by
        rcases j with ⟨_ | _ | _ | _ | r, hr⟩
        · unfold actBlock4Slot actLeg1 Xh; simp only [Fin.sum_univ_two, Fin.isValue]; ring
        · unfold actBlock4Slot actLeg2 Xh; simp only [Fin.sum_univ_two, Fin.isValue]; ring
        · unfold actBlock4Slot actLeg3Conj Xh; simp only [Fin.sum_univ_two, Fin.isValue]; ring
        · unfold actBlock4Slot actLeg4Conj Xh; simp only [Fin.sum_univ_two, Fin.isValue]; ring
        · omega
      rw [hlin, hp_ij, hm_ij]
      ring
    rw [hact_j j₁, hact_j j₂]
  · -- Multilinear 16-term expansion of `Xh - target` over `(b₀, b₁, b₂, b₃) : Bool^4`:
    let maskFn : Bool → Bool → Bool → Bool → Fin 4 → Bool := fun b₀ b₁ b₂ b₃ j =>
      match j with
      | 0 => b₀
      | 1 => b₁
      | 2 => b₂
      | 3 => b₃
    let W4 : Bool → Bool → Bool → Bool → (Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :=
      fun b₀ b₁ b₂ b₃ => W_sub (maskFn b₀ b₁ b₂ b₃)
    let hPow : Bool → Fin 4 → ℝ := fun b j => cond b (h ^ a_exp j) 1
    let signB : Bool → ℝ := fun b => cond b (-1) 1
    let parityExp (b₀ b₁ b₂ b₃ : Bool) : ℂ :=
      ((hPow b₀ 0 * hPow b₁ 1 * hPow b₂ 2 * hPow b₃ 3 : ℝ) : ℂ)
    let coeffP (b₀ b₁ b₂ b₃ : Bool) : ℂ := parityExp b₀ b₁ b₂ b₃
    let coeffM (b₀ b₁ b₂ b₃ : Bool) : ℂ :=
      ((signB b₀ * signB b₁ * signB b₂ * signB b₃ : ℝ) : ℂ) * parityExp b₀ b₁ b₂ b₃
    have hsplit_gen : ∀ (s : ℝ) (i₁ i₂ p₁ p₂ : Fin 2),
        tensorProd (fun j => fun t => v j t + ((s * h ^ a_exp j : ℝ) : ℂ) * w j t) i₁ i₂ p₁ p₂ =
        ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
          (((cond b₀ (s * h ^ a_exp 0) 1) *
             (cond b₁ (s * h ^ a_exp 1) 1) *
             (cond b₂ (s * h ^ a_exp 2) 1) *
             (cond b₃ (s * h ^ a_exp 3) 1) : ℝ) : ℂ) *
            W4 b₀ b₁ b₂ b₃ i₁ i₂ p₁ p₂ := by
      intro s i₁ i₂ p₁ p₂
      simp only [Fintype.sum_bool]
      unfold W4 W_sub maskFn tensorProd
      dsimp only [cond]
      simp only [ite_true, Bool.false_eq_true, ite_false, map_add, map_mul,
        Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_one]
      ring
    have hVp_exp : ∀ i₁ i₂ p₁ p₂,
        Vp i₁ i₂ p₁ p₂ = ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
          coeffP b₀ b₁ b₂ b₃ * W4 b₀ b₁ b₂ b₃ i₁ i₂ p₁ p₂ := by
      intro i₁ i₂ p₁ p₂
      have h1 := hsplit_gen 1 i₁ i₂ p₁ p₂
      have hvp_eq : vp = fun j t => v j t + ((1 * h ^ a_exp j : ℝ) : ℂ) * w j t := by
        funext j t; unfold vp; rw [one_mul]
      unfold Vp; rw [hvp_eq, h1]
      refine Finset.sum_congr rfl (fun b₀ _ => Finset.sum_congr rfl (fun b₁ _ =>
        Finset.sum_congr rfl (fun b₂ _ => Finset.sum_congr rfl (fun b₃ _ => ?_))))
      unfold coeffP parityExp hPow
      simp only [one_mul]
    have hVm_exp : ∀ i₁ i₂ p₁ p₂,
        Vm i₁ i₂ p₁ p₂ = ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
          coeffM b₀ b₁ b₂ b₃ * W4 b₀ b₁ b₂ b₃ i₁ i₂ p₁ p₂ := by
      intro i₁ i₂ p₁ p₂
      have h1 := hsplit_gen (-1) i₁ i₂ p₁ p₂
      have hvm_eq : vm = fun j t => v j t + (((-1) * h ^ a_exp j : ℝ) : ℂ) * w j t := by
        funext j t; unfold vm; push_cast; ring
      unfold Vm; rw [hvm_eq, h1]
      refine Finset.sum_congr rfl (fun b₀ _ => Finset.sum_congr rfl (fun b₁ _ =>
        Finset.sum_congr rfl (fun b₂ _ => Finset.sum_congr rfl (fun b₃ _ => ?_))))
      unfold coeffM parityExp hPow signB
      cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
        (dsimp only [cond]; push_cast; ring)
    -- Express target coefficient on `(b₀, b₁, b₂, b₃)` as `targetCoeff`:
    let targetCoeff : Bool → Bool → Bool → Bool → ℂ := fun b₀ b₁ b₂ b₃ =>
      match b₀, b₁, b₂, b₃ with
      | false, false, false, false => c
      | true, false, false, false => if J 0 then d else 0
      | false, true, false, false => if J 1 then d else 0
      | false, false, true, false => if J 2 then d else 0
      | false, false, false, true => if J 3 then d else 0
      | _, _, _, _ => 0
    have htarget_exp : ∀ i₁ i₂ p₁ p₂,
        target i₁ i₂ p₁ p₂ = ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
          targetCoeff b₀ b₁ b₂ b₃ * W4 b₀ b₁ b₂ b₃ i₁ i₂ p₁ p₂ := by
      intro i₁ i₂ p₁ p₂
      unfold target V0 Wj W4 W_sub maskFn targetCoeff
      simp only [Fintype.sum_bool, Fin.sum_univ_four]
      have h0 : (fun k : Fin 4 => if k = 0 then w k else v k) =
          (fun j : Fin 4 =>
            if (match j with | 0 => true | 1 => false | 2 => false | 3 => false)
            then w j else v j) := by
        funext k; rcases fin4_eq k with rfl | rfl | rfl | rfl <;> rfl
      have h1 : (fun k : Fin 4 => if k = 1 then w k else v k) =
          (fun j : Fin 4 =>
            if (match j with | 0 => false | 1 => true | 2 => false | 3 => false)
            then w j else v j) := by
        funext k; rcases fin4_eq k with rfl | rfl | rfl | rfl <;> rfl
      have h2 : (fun k : Fin 4 => if k = 2 then w k else v k) =
          (fun j : Fin 4 =>
            if (match j with | 0 => false | 1 => false | 2 => true | 3 => false)
            then w j else v j) := by
        funext k; rcases fin4_eq k with rfl | rfl | rfl | rfl <;> rfl
      have h3 : (fun k : Fin 4 => if k = 3 then w k else v k) =
          (fun j : Fin 4 =>
            if (match j with | 0 => false | 1 => false | 2 => false | 3 => true)
            then w j else v j) := by
        funext k; rcases fin4_eq k with rfl | rfl | rfl | rfl <;> rfl
      have hv0 : v = fun j : Fin 4 =>
          if (match j with | 0 => false | 1 => false | 2 => false | 3 => false)
          then w j else v j := by
        funext k; rcases fin4_eq k with rfl | rfl | rfl | rfl <;> rfl
      rw [← h0, ← h1, ← h2, ← h3, ← hv0]
      have hmulJ : ∀ j : Fin 4, d * (if J j then Wj j i₁ i₂ p₁ p₂ else 0) =
          (if J j then d else 0) * Wj j i₁ i₂ p₁ p₂ := fun j => by
        by_cases hj : J j
        · have hi1 : (if J j then Wj j i₁ i₂ p₁ p₂ else 0) = Wj j i₁ i₂ p₁ p₂ := by simp [hj]
          have hi2 : (if J j then d else 0) = d := by simp [hj]
          rw [hi1, hi2]
        · have hi1 : (if J j then Wj j i₁ i₂ p₁ p₂ else 0) = 0 := by simp [hj]
          have hi2 : (if J j then d else 0) = 0 := by simp [hj]
          rw [hi1, hi2, mul_zero, zero_mul]
      rw [mul_add, mul_add, mul_add, hmulJ 0, hmulJ 1, hmulJ 2, hmulJ 3]
      ring
    let diffCoeff : Bool → Bool → Bool → Bool → ℂ := fun b₀ b₁ b₂ b₃ =>
      c * ((coeffP b₀ b₁ b₂ b₃ + coeffM b₀ b₁ b₂ b₃) / 2) +
        d * ((coeffP b₀ b₁ b₂ b₃ - coeffM b₀ b₁ b₂ b₃) / (2 * ha0_c)) -
        targetCoeff b₀ b₁ b₂ b₃
    have hdiff_exp : ∀ i₁ i₂ p₁ p₂,
        Xh i₁ i₂ p₁ p₂ - target i₁ i₂ p₁ p₂ =
          ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
            diffCoeff b₀ b₁ b₂ b₃ * W4 b₀ b₁ b₂ b₃ i₁ i₂ p₁ p₂ := by
      intro i₁ i₂ p₁ p₂
      unfold Xh
      rw [hVp_exp, hVm_exp, htarget_exp]
      simp only [Fintype.sum_bool]
      unfold diffCoeff
      ring
    have hrpow_le : ∀ e : ℝ, 1 ≤ e → h ^ e ≤ h := fun e he => by
      have h1 := Real.rpow_le_rpow_of_exponent_ge hh0 hh1 he
      rwa [Real.rpow_one] at h1
    have hpow_pos : ∀ j, 0 < h ^ a_exp j := fun j => Real.rpow_pos_of_pos hh0 (a_exp j)
    have hcoeff_bd : ∀ b₀ b₁ b₂ b₃ : Bool,
        ‖diffCoeff b₀ b₁ b₂ b₃‖ ≤ (‖c‖ + ‖d‖ + 1) * h := by
      intro b₀ b₁ b₂ b₃
      have ha0_div : ∀ e : ℝ, h ^ e / h ^ a₀ = h ^ (e - a₀) := fun e => by
        rw [sub_eq_add_neg, Real.rpow_add hh0, Real.rpow_neg hh0.le, div_eq_mul_inv]
      have hJ_spec : ∀ j, (J j → a_exp j = a₀) ∧ (¬ J j → a₀ + 1 ≤ a_exp j) := fun j => by
        have hj := ha_exp j
        by_cases hJ : J j
        · have hi : (if J j then a_exp j = a₀ else a₀ + 1 ≤ a_exp j) = (a_exp j = a₀) := by
            simp [hJ]
          rw [hi] at hj; exact ⟨fun _ => hj, fun hc => absurd hJ hc⟩
        · have hi : (if J j then a_exp j = a₀ else a₀ + 1 ≤ a_exp j) = (a₀ + 1 ≤ a_exp j) := by
            simp [hJ]
          rw [hi] at hj; exact ⟨fun hc => absurd hc hJ, fun _ => hj⟩
      have hodd_one : ∀ (j : Fin 4),
          ‖c * (((h ^ a_exp j : ℝ) : ℂ) + -((h ^ a_exp j : ℝ) : ℂ)) / 2 +
            d * ((((h ^ a_exp j : ℝ) : ℂ) - -((h ^ a_exp j : ℝ) : ℂ)) / (2 * ha0_c)) -
            (if J j then d else 0)‖ ≤ (‖c‖ + ‖d‖ + 1) * h := by
        intro j
        have h0c : c * (((h ^ a_exp j : ℝ) : ℂ) + -((h ^ a_exp j : ℝ) : ℂ)) / 2 = 0 := by ring
        have hsub : (((h ^ a_exp j : ℝ) : ℂ) - -((h ^ a_exp j : ℝ) : ℂ)) / (2 * ha0_c) =
            ((h ^ (a_exp j - a₀) : ℝ) : ℂ) := by
          have hdiv : ((h ^ a_exp j : ℝ) : ℂ) / ha0_c = ((h ^ (a_exp j - a₀) : ℝ) : ℂ) := by
            unfold ha0_c; rw [← Complex.ofReal_div, ha0_div]
          calc
            (((h ^ a_exp j : ℝ) : ℂ) - -((h ^ a_exp j : ℝ) : ℂ)) / (2 * ha0_c)
                = ((h ^ a_exp j : ℝ) : ℂ) / ha0_c := by ring
            _ = ((h ^ (a_exp j - a₀) : ℝ) : ℂ) := hdiv
        have hrew : c * (((h ^ a_exp j : ℝ) : ℂ) + -((h ^ a_exp j : ℝ) : ℂ)) / 2 +
            d * ((((h ^ a_exp j : ℝ) : ℂ) - -((h ^ a_exp j : ℝ) : ℂ)) / (2 * ha0_c)) -
            (if J j then d else 0) =
            d * ((h ^ (a_exp j - a₀) : ℝ) : ℂ) - (if J j then d else 0) := by
          rw [h0c, zero_add, hsub]
        rw [hrew]
        by_cases hj : J j
        · have hi : (if J j then d else 0) = d := by simp [hj]
          have ha_eq : a_exp j = a₀ := (hJ_spec j).1 hj
          rw [hi, ha_eq, sub_self, Real.rpow_zero, Complex.ofReal_one, mul_one, sub_self,
            norm_zero]
          positivity
        · have hi : (if J j then d else 0) = 0 := by simp [hj]
          have ha_ge1 : 1 ≤ a_exp j - a₀ := by linarith [(hJ_spec j).2 hj]
          rw [hi, sub_zero, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_pos_of_pos hh0 _).le]
          have hle := mul_le_mul_of_nonneg_left (hrpow_le _ ha_ge1) (norm_nonneg d)
          nlinarith [norm_nonneg c, hh0]
      have heven_2 : ∀ e₁ e₂ : Fin 4,
          ‖c * ((h ^ a_exp e₁ * h ^ a_exp e₂ : ℝ) : ℂ)‖ ≤ (‖c‖ + ‖d‖ + 1) * h := by
        intro e₁ e₂
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (hpow_pos e₁).le (hpow_pos e₂).le),
          ← Real.rpow_add hh0]
        have hsum1 : 1 ≤ a_exp e₁ + a_exp e₂ := by
          linarith [ha_ge e₁, ha_ge e₂, ha0]
        have hle := mul_le_mul_of_nonneg_left (hrpow_le _ hsum1) (norm_nonneg c)
        nlinarith [norm_nonneg d, hh0]
      have hodd_3 : ∀ e₁ e₂ e₃ : Fin 4,
          ‖d * (((h ^ a_exp e₁ * h ^ a_exp e₂ * h ^ a_exp e₃ : ℝ) : ℂ) / ha0_c)‖ ≤
            (‖c‖ + ‖d‖ + 1) * h := by
        intro e₁ e₂ e₃
        have hreal : ((h ^ a_exp e₁ * h ^ a_exp e₂ * h ^ a_exp e₃ : ℝ) : ℂ) / ha0_c =
            ((h ^ (a_exp e₁ + a_exp e₂ + a_exp e₃ - a₀) : ℝ) : ℂ) := by
          unfold ha0_c
          rw [← Complex.ofReal_div, ← Real.rpow_add hh0, ← Real.rpow_add hh0, ha0_div]
        rw [hreal, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_pos_of_pos hh0 _).le]
        have hsum1 : 1 ≤ a_exp e₁ + a_exp e₂ + a_exp e₃ - a₀ := by
          linarith [ha_ge e₁, ha_ge e₂, ha_ge e₃, ha0]
        have hle := mul_le_mul_of_nonneg_left (hrpow_le _ hsum1) (norm_nonneg d)
        nlinarith [norm_nonneg c, hh0]
      unfold diffCoeff coeffP coeffM parityExp hPow signB targetCoeff
      have h4_even : ‖c * ((h ^ a_exp 0 * h ^ a_exp 1 * h ^ a_exp 2 * h ^ a_exp 3 : ℝ) : ℂ)‖ ≤
          (‖c‖ + ‖d‖ + 1) * h := by
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hpow_pos 0).le
            (hpow_pos 1).le) (hpow_pos 2).le) (hpow_pos 3).le),
          ← Real.rpow_add hh0, ← Real.rpow_add hh0, ← Real.rpow_add hh0]
        have hsum1 : 1 ≤ a_exp 0 + a_exp 1 + a_exp 2 + a_exp 3 := by
          linarith [ha_ge 0, ha_ge 1, ha_ge 2, ha_ge 3, ha0]
        have hle := mul_le_mul_of_nonneg_left (hrpow_le _ hsum1) (norm_nonneg c)
        nlinarith [norm_nonneg d, hh0]
      have hodd3_id : ∀ x : ℂ,
          c * ((x + (-1 : ℂ) * x) / 2) + d * ((x - (-1 : ℂ) * x) / (2 * ha0_c)) - 0 =
            d * (x / ha0_c) := by
        intro x
        have h0c : x + (-1 : ℂ) * x = 0 := by ring
        have h2x : x - (-1 : ℂ) * x = 2 * x := by ring
        rw [h0c, h2x, zero_div, mul_zero, zero_add, sub_zero]
        congr 1
        exact mul_div_mul_left x ha0_c (by norm_num : (2 : ℂ) ≠ 0)
      cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> dsimp only [cond]
      · calc
          ‖_‖ = ‖(0 : ℂ)‖ := congrArg norm (by push_cast; ring)
          _ ≤ (‖c‖ + ‖d‖ + 1) * h := by rw [norm_zero]; positivity
      · calc
          ‖_‖ = ‖c * (((h ^ a_exp 3 : ℝ) : ℂ) + -((h ^ a_exp 3 : ℝ) : ℂ)) / 2 +
              d * ((((h ^ a_exp 3 : ℝ) : ℂ) - -((h ^ a_exp 3 : ℝ) : ℂ)) / (2 * ha0_c)) -
              (if J 3 then d else 0)‖ := congrArg norm (by push_cast; ring)
          _ ≤ (‖c‖ + ‖d‖ + 1) * h := hodd_one 3
      · calc
          ‖_‖ = ‖c * (((h ^ a_exp 2 : ℝ) : ℂ) + -((h ^ a_exp 2 : ℝ) : ℂ)) / 2 +
              d * ((((h ^ a_exp 2 : ℝ) : ℂ) - -((h ^ a_exp 2 : ℝ) : ℂ)) / (2 * ha0_c)) -
              (if J 2 then d else 0)‖ := congrArg norm (by push_cast; ring)
          _ ≤ (‖c‖ + ‖d‖ + 1) * h := hodd_one 2
      · calc
          ‖_‖ = ‖c * ((h ^ a_exp 2 * h ^ a_exp 3 : ℝ) : ℂ)‖ := congrArg norm (by push_cast; ring)
          _ ≤ (‖c‖ + ‖d‖ + 1) * h := heven_2 2 3
      · calc
          ‖_‖ = ‖c * (((h ^ a_exp 1 : ℝ) : ℂ) + -((h ^ a_exp 1 : ℝ) : ℂ)) / 2 +
              d * ((((h ^ a_exp 1 : ℝ) : ℂ) - -((h ^ a_exp 1 : ℝ) : ℂ)) / (2 * ha0_c)) -
              (if J 1 then d else 0)‖ := congrArg norm (by push_cast; ring)
          _ ≤ (‖c‖ + ‖d‖ + 1) * h := hodd_one 1
      · calc
          ‖_‖ = ‖c * ((h ^ a_exp 1 * h ^ a_exp 3 : ℝ) : ℂ)‖ := congrArg norm (by push_cast; ring)
          _ ≤ (‖c‖ + ‖d‖ + 1) * h := heven_2 1 3
      · calc
          ‖_‖ = ‖c * ((h ^ a_exp 1 * h ^ a_exp 2 : ℝ) : ℂ)‖ := congrArg norm (by push_cast; ring)
          _ ≤ (‖c‖ + ‖d‖ + 1) * h := heven_2 1 2
      · calc
          ‖_‖ = ‖d * (((h ^ a_exp 1 * h ^ a_exp 2 * h ^ a_exp 3 : ℝ) : ℂ) / ha0_c)‖ := by
              refine congrArg norm ?_
              have h1 : ((1 * h ^ a_exp 1 * h ^ a_exp 2 * h ^ a_exp 3 : ℝ) : ℂ) =
                  ((h ^ a_exp 1 * h ^ a_exp 2 * h ^ a_exp 3 : ℝ) : ℂ) := by rw [one_mul]
              have hm : ((1 * (-1 : ℝ) * (-1 : ℝ) * (-1 : ℝ) : ℝ) : ℂ) = (-1 : ℂ) := by
                push_cast; ring
              rw [h1, hm]; exact hodd3_id _
          _ ≤ (‖c‖ + ‖d‖ + 1) * h := hodd_3 1 2 3
      · calc
          ‖_‖ = ‖c * (((h ^ a_exp 0 : ℝ) : ℂ) + -((h ^ a_exp 0 : ℝ) : ℂ)) / 2 +
              d * ((((h ^ a_exp 0 : ℝ) : ℂ) - -((h ^ a_exp 0 : ℝ) : ℂ)) / (2 * ha0_c)) -
              (if J 0 then d else 0)‖ := congrArg norm (by push_cast; ring)
          _ ≤ (‖c‖ + ‖d‖ + 1) * h := hodd_one 0
      · calc
          ‖_‖ = ‖c * ((h ^ a_exp 0 * h ^ a_exp 3 : ℝ) : ℂ)‖ := congrArg norm (by push_cast; ring)
          _ ≤ (‖c‖ + ‖d‖ + 1) * h := heven_2 0 3
      · calc
          ‖_‖ = ‖c * ((h ^ a_exp 0 * h ^ a_exp 2 : ℝ) : ℂ)‖ := congrArg norm (by push_cast; ring)
          _ ≤ (‖c‖ + ‖d‖ + 1) * h := heven_2 0 2
      · calc
          ‖_‖ = ‖d * (((h ^ a_exp 0 * h ^ a_exp 2 * h ^ a_exp 3 : ℝ) : ℂ) / ha0_c)‖ := by
              refine congrArg norm ?_
              have h1 : ((h ^ a_exp 0 * 1 * h ^ a_exp 2 * h ^ a_exp 3 : ℝ) : ℂ) =
                  ((h ^ a_exp 0 * h ^ a_exp 2 * h ^ a_exp 3 : ℝ) : ℂ) := by rw [mul_one]
              have hm : (((-1 : ℝ) * 1 * (-1 : ℝ) * (-1 : ℝ) : ℝ) : ℂ) = (-1 : ℂ) := by
                push_cast; ring
              rw [h1, hm]; exact hodd3_id _
          _ ≤ (‖c‖ + ‖d‖ + 1) * h := hodd_3 0 2 3
      · calc
          ‖_‖ = ‖c * ((h ^ a_exp 0 * h ^ a_exp 1 : ℝ) : ℂ)‖ := congrArg norm (by push_cast; ring)
          _ ≤ (‖c‖ + ‖d‖ + 1) * h := heven_2 0 1
      · calc
          ‖_‖ = ‖d * (((h ^ a_exp 0 * h ^ a_exp 1 * h ^ a_exp 3 : ℝ) : ℂ) / ha0_c)‖ := by
              refine congrArg norm ?_
              have h1 : ((h ^ a_exp 0 * h ^ a_exp 1 * 1 * h ^ a_exp 3 : ℝ) : ℂ) =
                  ((h ^ a_exp 0 * h ^ a_exp 1 * h ^ a_exp 3 : ℝ) : ℂ) := by rw [mul_one]
              have hm : (((-1 : ℝ) * (-1 : ℝ) * 1 * (-1 : ℝ) : ℝ) : ℂ) = (-1 : ℂ) := by
                push_cast; ring
              rw [h1, hm]; exact hodd3_id _
          _ ≤ (‖c‖ + ‖d‖ + 1) * h := hodd_3 0 1 3
      · calc
          ‖_‖ = ‖d * (((h ^ a_exp 0 * h ^ a_exp 1 * h ^ a_exp 2 : ℝ) : ℂ) / ha0_c)‖ := by
              refine congrArg norm ?_
              have h1 : ((h ^ a_exp 0 * h ^ a_exp 1 * h ^ a_exp 2 * 1 : ℝ) : ℂ) =
                  ((h ^ a_exp 0 * h ^ a_exp 1 * h ^ a_exp 2 : ℝ) : ℂ) := by rw [mul_one]
              have hm : (((-1 : ℝ) * (-1 : ℝ) * (-1 : ℝ) * 1 : ℝ) : ℂ) = (-1 : ℂ) := by
                push_cast; ring
              rw [h1, hm]; exact hodd3_id _
          _ ≤ (‖c‖ + ‖d‖ + 1) * h := hodd_3 0 1 2
      · calc
          ‖_‖ = ‖c * ((h ^ a_exp 0 * h ^ a_exp 1 * h ^ a_exp 2 * h ^ a_exp 3 : ℝ) : ℂ)‖ :=
              congrArg norm (by push_cast; ring)
          _ ≤ (‖c‖ + ‖d‖ + 1) * h := h4_even
    have hmink4 : ∀ (P Q : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ),
        Real.sqrt (frobSq4 (fun i₁ i₂ p₁ p₂ => P i₁ i₂ p₁ p₂ + Q i₁ i₂ p₁ p₂)) ≤
          Real.sqrt (frobSq4 P) + Real.sqrt (frobSq4 Q) := by
      intro P Q
      let toF : (Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) →
          (Fin 2 × Fin 2 × Fin 2 × Fin 2 → ℂ) := fun X p => X p.1 p.2.1 p.2.2.1 p.2.2.2
      have hf : ∀ X, frobSq4 X = ∑ p : Fin 2 × Fin 2 × Fin 2 × Fin 2,
          Complex.normSq (toF X p) := fun X => by
        unfold frobSq4 toF; simp only [Fintype.sum_prod_type]
      rw [hf, hf P, hf Q]
      let e := (Fintype.equivFin (Fin 2 × Fin 2 × Fin 2 × Fin 2)).symm
      have heq : ∀ f : Fin 2 × Fin 2 × Fin 2 × Fin 2 → ℂ,
          ∑ p, Complex.normSq (f p) = ∑ t : Fin 16, Complex.normSq (f (e t)) :=
        fun f => (Fintype.sum_equiv e (fun t => Complex.normSq (f (e t)))
          (fun p => Complex.normSq (f p)) (fun _ => rfl)).symm
      rw [heq (toF (fun i₁ i₂ p₁ p₂ => P i₁ i₂ p₁ p₂ + Q i₁ i₂ p₁ p₂)),
        heq (toF P), heq (toF Q)]
      exact minkowski_fin_complex (fun t => toF P (e t)) (fun t => toF Q (e t))
    have hsum_tri : ∀ {m : ℕ} (f : Fin m → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ),
        Real.sqrt (frobSq4 (fun i₁ i₂ p₁ p₂ => ∑ t : Fin m, f t i₁ i₂ p₁ p₂)) ≤
          ∑ t : Fin m, Real.sqrt (frobSq4 (f t)) := by
      intro m
      induction m with
      | zero =>
          intro f
          simp only [Finset.univ_eq_empty, Finset.sum_empty]
          unfold frobSq4; simp only [Complex.normSq_zero, Finset.sum_const_zero, Real.sqrt_zero,
            le_refl]
      | succ m ih =>
          intro f
          have hrew : (fun i₁ i₂ p₁ p₂ => ∑ t : Fin (m + 1), f t i₁ i₂ p₁ p₂) =
              fun i₁ i₂ p₁ p₂ => f 0 i₁ i₂ p₁ p₂ + ∑ t : Fin m, f t.succ i₁ i₂ p₁ p₂ := by
            funext i₁ i₂ p₁ p₂; exact Fin.sum_univ_succ _
          rw [hrew, Fin.sum_univ_succ]
          exact (hmink4 (f 0) _).trans (add_le_add (le_refl _) (ih (fun t => f t.succ)))
    have hscale4 : ∀ (z : ℂ) (W : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ),
        Real.sqrt (frobSq4 (fun i₁ i₂ p₁ p₂ => z * W i₁ i₂ p₁ p₂)) =
          ‖z‖ * Real.sqrt (frobSq4 W) := by
      intro z W
      unfold frobSq4
      simp only [Complex.normSq_mul, ← Finset.mul_sum]
      rw [Real.sqrt_mul (Complex.normSq_nonneg z), ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg z)]
    have hrew16 : (fun i₁ i₂ p₁ p₂ => Xh i₁ i₂ p₁ p₂ - target i₁ i₂ p₁ p₂) =
        fun i₁ i₂ p₁ p₂ => ∑ p : Bool × Bool × Bool × Bool,
          diffCoeff p.1 p.2.1 p.2.2.1 p.2.2.2 * W4 p.1 p.2.1 p.2.2.1 p.2.2.2 i₁ i₂ p₁ p₂ := by
      funext i₁ i₂ p₁ p₂
      rw [hdiff_exp]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun b₀ _ => ?_)
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun b₁ _ => ?_)
      rw [Fintype.sum_prod_type]
    obtain ⟨eB⟩ : Nonempty (Fin 16 ≃ Bool × Bool × Bool × Bool) :=
      ⟨(Fintype.equivFin (Bool × Bool × Bool × Bool)).symm⟩
    have hrew_fin : (fun i₁ i₂ p₁ p₂ => Xh i₁ i₂ p₁ p₂ - target i₁ i₂ p₁ p₂) =
        fun i₁ i₂ p₁ p₂ => ∑ t : Fin 16,
          let p := eB t
          diffCoeff p.1 p.2.1 p.2.2.1 p.2.2.2 * W4 p.1 p.2.1 p.2.2.1 p.2.2.2 i₁ i₂ p₁ p₂ := by
      rw [hrew16]
      funext i₁ i₂ p₁ p₂
      exact (Fintype.sum_equiv eB (fun t =>
        let p := eB t
        diffCoeff p.1 p.2.1 p.2.2.1 p.2.2.2 * W4 p.1 p.2.1 p.2.2.1 p.2.2.2 i₁ i₂ p₁ p₂)
        (fun p => diffCoeff p.1 p.2.1 p.2.2.1 p.2.2.2 * W4 p.1 p.2.1 p.2.2.1 p.2.2.2 i₁ i₂ p₁ p₂)
        (fun _ => rfl)).symm
    rw [hrew_fin]
    have hsum_bd := hsum_tri (fun t i₁ i₂ p₁ p₂ =>
      let p := eB t
      diffCoeff p.1 p.2.1 p.2.2.1 p.2.2.2 * W4 p.1 p.2.1 p.2.2.1 p.2.2.2 i₁ i₂ p₁ p₂)
    have hterm_le : ∀ t : Fin 16,
        Real.sqrt (frobSq4 (fun i₁ i₂ p₁ p₂ =>
          let p := eB t
          diffCoeff p.1 p.2.1 p.2.2.1 p.2.2.2 * W4 p.1 p.2.1 p.2.2.1 p.2.2.2 i₁ i₂ p₁ p₂)) ≤
          Mnorm * h := by
      intro t
      let p := eB t
      rw [hscale4 (diffCoeff p.1 p.2.1 p.2.2.1 p.2.2.2) (W4 p.1 p.2.1 p.2.2.1 p.2.2.2)]
      have hc := hcoeff_bd p.1 p.2.1 p.2.2.1 p.2.2.2
      have hW_le : Real.sqrt (frobSq4 (W4 p.1 p.2.1 p.2.2.1 p.2.2.2)) ≤
          ∑ mask : Fin 4 → Bool, Real.sqrt (frobSq4 (W_sub mask)) :=
        Finset.single_le_sum (f := fun mask : Fin 4 → Bool => Real.sqrt (frobSq4 (W_sub mask)))
          (fun _ _ => Real.sqrt_nonneg _)
          (Finset.mem_univ (maskFn p.1 p.2.1 p.2.2.1 p.2.2.2))
      have hmul := mul_le_mul hc hW_le (Real.sqrt_nonneg _) (by positivity)
      calc
        ‖diffCoeff p.1 p.2.1 p.2.2.1 p.2.2.2‖ *
            Real.sqrt (frobSq4 (W4 p.1 p.2.1 p.2.2.1 p.2.2.2))
            ≤ ((‖c‖ + ‖d‖ + 1) * h) *
                ∑ mask : Fin 4 → Bool, Real.sqrt (frobSq4 (W_sub mask)) := hmul
        _ = Mnorm * h := by unfold Mnorm; ring
    have htot16 : ∑ t : Fin 16, Real.sqrt (frobSq4 (fun i₁ i₂ p₁ p₂ =>
        let p := eB t
        diffCoeff p.1 p.2.1 p.2.2.1 p.2.2.2 * W4 p.1 p.2.1 p.2.2.1 p.2.2.2 i₁ i₂ p₁ p₂)) ≤
        (16 * Mnorm + 1) * h := by
      calc
        ∑ t : Fin 16, Real.sqrt (frobSq4 (fun i₁ i₂ p₁ p₂ =>
          let p := eB t
          diffCoeff p.1 p.2.1 p.2.2.1 p.2.2.2 * W4 p.1 p.2.1 p.2.2.1 p.2.2.2 i₁ i₂ p₁ p₂))
            ≤ ∑ _ : Fin 16, Mnorm * h := Finset.sum_le_sum (fun t _ => hterm_le t)
        _ = 16 * (Mnorm * h) := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat]
        _ ≤ (16 * Mnorm + 1) * h := by nlinarith [hh0]
    exact hsum_bd.trans htot16

/-- **Claim I14 (Necessity of Same-Sign Slot Comparisons After Deletion)**:
Removing one vertex (`1`) from a 2-vertex fourth-order block `B₄` at `(0, 0, 1, 1)` leaves two
active *positive* positions on vertex `0`. Omitting same-sign comparisons `(0 < 1)` on `S = {0}`
permits normalized solutions (`diag(1, -1)`), whereas keeping all same-sign comparisons as in (68)
forces `ker A_S = {0}` and certifies incompatibility with positive radius. -/
theorem i14_same_sign_obstruction_witness :
    let val : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ := fun i₁ i₂ p₁ p₂ =>
      match p₁, p₂ with
      | 0, 0 => id2C i₁ i₂
      | 1, 1 => mat2C 1 0 0 Complex.I i₁ i₂
      | 0, 1 => mat2C 0 1 0 0 i₁ i₂
      | _, _ => 0
    let X : WhitenedList 2 0 1 :=
      { b2 := Fin.elim0
        b4 := fun _ => ⟨0, 0, 1, 1, val⟩ }
    let S : Fin 2 → Prop := fun f => f = 0
    (∀ T : Fin 2 → Traceless2C, InKerA S X T → T 0 = ⟨0, 0, 0⟩) ∧
    (¬ ∃ T : Fin 2 → Traceless2C, IsCompatibleS S X T) := by
  intro val X S
  have hker0 : ∀ T : Fin 2 → Traceless2C, InKerA S X T → T 0 = ⟨0, 0, 0⟩ := by
    intro T hker
    have h01 := hker.2 0 0 1 (by decide) rfl rfl
    have h01_00 := congrFun (congrFun (congrFun (congrFun h01 0) 1) 0) 0
    have h01_11 := congrFun (congrFun (congrFun (congrFun h01 0) 1) 1) 1
    have h01_p := congrArg (fun M => M 0 1 0 1) h01
    unfold actBlock4Slot actLeg1 actLeg2 Traceless2C.toMat X Block4.slotVertex val id2C
      mat2C at h01_00 h01_11 h01_p
    simp only [Fin.sum_univ_two, Fin.isValue, mul_zero, add_zero, zero_add, mul_one]
      at h01_00 h01_11 h01_p
    have hbc : (T 0).b = (T 0).c := h01_00
    have hcI : (T 0).c = (T 0).b * Complex.I := h01_11.symm
    have hb0 : (T 0).b = 0 := by
      have hfac : (1 - Complex.I) * (T 0).b = 0 := by linear_combination hcI + hbc
      have h1mi : (1 - Complex.I) ≠ 0 := by
        intro hc
        have hre := congrArg Complex.re hc
        simp only [Complex.sub_re, Complex.one_re, Complex.I_re, Complex.zero_re] at hre
        norm_num at hre
      exact (mul_eq_zero.mp hfac).resolve_left h1mi
    have hc0 : (T 0).c = 0 := by rw [← hbc, hb0]
    have hp0 : (T 0).p = 0 := by linear_combination (1 / 2 : ℂ) * h01_p
    cases h0 : T 0 with | mk p b c =>
    rw [h0] at hp0 hb0 hc0
    dsimp only at hp0 hb0 hc0
    rw [hp0, hb0, hc0]
  refine ⟨hker0, ?_⟩
  rintro ⟨T, hker, hq⟩
  have hT0 := hker0 T hker
  have hq0 := hq 0 rfl
  rw [hT0] at hq0
  unfold Traceless2C.q at hq0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hq0
  exact zero_ne_one hq0

end ClaimI14

/-! ## Section 5: Claim I15 — Half-Integer Demixing-Gain Blowup Law -/

section ClaimI15

/-- **Claim I15 (Equations 76-77, Core Layer Decay Kernel)**:
Let `T` be a normalized traceless involution (`q(T) = 1`) and `U` be a projection satisfying
`q(U) = -(r^2)` (`r ≥ 0`) with `‖T - U‖_F ≤ ξ` (`0 ≤ ξ`):
1. (Eq 76): `1 + r^2 ≤ ξ * (2 * ‖U‖_F + ξ)`.
2. (Eq 77): If `‖U‖_F ≤ C' * r` and `ξ = C_S * δ * M` (`C', C_S, δ, M ≥ 0`), then
   `‖T‖_F ≤ (C' * √(2 + 4 * C'^2) + 1) * C_S * δ * M`.
3. Base layer (`r ≥ 0`, `‖U‖_F ≤ M + ξ`, `ξ = C_S * δ * M`, `0 < δ ≤ 1`, `0 < C_S`):
   `1 ≤ (2 * C_S + 3 * C_S^2) * δ * M^2`. -/
theorem i15_layer_decay_kernel (T U : Traceless2C) (r ξ : ℝ) (hr : 0 ≤ r) (hξ : 0 ≤ ξ)
    (hqT : T.q = 1) (hqU : U.q = -((r ^ 2 : ℝ) : ℂ))
    (hdist : frobNorm2C (fun i j => T.toMat i j - U.toMat i j) ≤ ξ) :
    (1 + r ^ 2 ≤ ξ * (2 * U.frobNorm + ξ)) ∧
    (∀ C' C_S δ M : ℝ, 0 ≤ C' → 0 ≤ C_S → 0 ≤ δ → 0 ≤ M →
      U.frobNorm ≤ C' * r → ξ = C_S * δ * M →
      T.frobNorm ≤ (C' * Real.sqrt (2 + 4 * C' ^ 2) + 1) * C_S * δ * M) ∧
    (∀ C_S δ M : ℝ, 0 < C_S → 0 < δ → δ ≤ 1 → 0 ≤ M →
      U.frobNorm ≤ M + ξ → ξ = C_S * δ * M →
      1 ≤ (2 * C_S + 3 * C_S ^ 2) * δ * M ^ 2) := by
  let Δ : Traceless2C := ⟨T.p - U.p, T.b - U.b, T.c - U.c⟩
  have hΔ_eq : (fun i j => T.toMat i j - U.toMat i j) = Δ.toMat := by
    rw [mat2C_eq_iff]; unfold Δ Traceless2C.toMat mat2C; refine ⟨rfl, rfl, rfl, ?_⟩; ring
  have hΔ_norm : Δ.frobNorm ≤ ξ := by
    unfold Traceless2C.frobNorm; rw [Δ.frobSq_eq_frobSq2C, ← hΔ_eq]; exact hdist
  have hΔ_sq : Δ.frobSq ≤ ξ ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hΔ_norm 2
    rwa [Real.sq_sqrt Δ.frobSq_nonneg] at hsq
  have hq_diff : T.q - U.q =
      2 * U.p * Δ.p + U.b * Δ.c + U.c * Δ.b + (Δ.p ^ 2 + Δ.b * Δ.c) := by
    unfold Traceless2C.q Δ; ring
  have hq_lhs : ‖T.q - U.q‖ = 1 + r ^ 2 := by
    rw [hqT, hqU, sub_neg_eq_add]
    have hcast : (1 : ℂ) + ((r ^ 2 : ℝ) : ℂ) = ((1 + r ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hcross_le : ‖2 * U.p * Δ.p + U.b * Δ.c + U.c * Δ.b‖ ≤ U.frobNorm * ξ := by
    let x : Fin 3 → ℝ := fun i => match i with
      | 0 => Real.sqrt 2 * ‖U.p‖
      | 1 => ‖U.b‖
      | 2 => ‖U.c‖
    let y : Fin 3 → ℝ := fun i => match i with
      | 0 => Real.sqrt 2 * ‖Δ.p‖
      | 1 => ‖Δ.c‖
      | 2 => ‖Δ.b‖
    have hx_sq : vecSqNorm x = U.frobSq := by
      unfold vecSqNorm x Traceless2C.frobSq
      rw [Fin.sum_univ_three]
      simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.sq_norm]
    have hy_sq : vecSqNorm y = Δ.frobSq := by
      unfold vecSqNorm y Traceless2C.frobSq
      rw [Fin.sum_univ_three]
      simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.sq_norm]
      ring
    have hdp : dotProd x y = 2 * ‖U.p‖ * ‖Δ.p‖ + ‖U.b‖ * ‖Δ.c‖ + ‖U.c‖ * ‖Δ.b‖ := by
      unfold dotProd x y
      rw [Fin.sum_univ_three]
      have hrt : Real.sqrt 2 * ‖U.p‖ * (Real.sqrt 2 * ‖Δ.p‖) = 2 * ‖U.p‖ * ‖Δ.p‖ := by
        have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        calc
          Real.sqrt 2 * ‖U.p‖ * (Real.sqrt 2 * ‖Δ.p‖)
              = (Real.sqrt 2 * Real.sqrt 2) * ‖U.p‖ * ‖Δ.p‖ := by ring
          _ = 2 * ‖U.p‖ * ‖Δ.p‖ := by rw [hs]
      dsimp only
      rw [hrt]
    have hcs := dotProd_le_vecNorm_mul x y
    unfold vecNorm at hcs
    rw [hx_sq, hy_sq, hdp] at hcs
    have htri : ‖2 * U.p * Δ.p + U.b * Δ.c + U.c * Δ.b‖ ≤
        2 * ‖U.p‖ * ‖Δ.p‖ + ‖U.b‖ * ‖Δ.c‖ + ‖U.c‖ * ‖Δ.b‖ := by
      have h1 := norm_add_le (2 * U.p * Δ.p + U.b * Δ.c) (U.c * Δ.b)
      have h2 := norm_add_le (2 * U.p * Δ.p) (U.b * Δ.c)
      have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [norm_mul] at h1
      rw [norm_mul, norm_mul, norm_mul, hnorm2] at h2
      linarith
    have hmul : U.frobNorm * Δ.frobNorm ≤ U.frobNorm * ξ :=
      mul_le_mul_of_nonneg_left hΔ_norm (Real.sqrt_nonneg _)
    exact htri.trans (hcs.trans hmul)
  have hquad_le : ‖Δ.p ^ 2 + Δ.b * Δ.c‖ ≤ ξ ^ 2 := by
    have h1 : ‖Δ.p ^ 2 + Δ.b * Δ.c‖ ≤ ‖Δ.p‖ ^ 2 + ‖Δ.b‖ * ‖Δ.c‖ :=
      (norm_add_le _ _).trans (by rw [norm_pow, norm_mul])
    have h2 : ‖Δ.p‖ ^ 2 + ‖Δ.b‖ * ‖Δ.c‖ ≤ Δ.frobSq := by
      have hbc : 2 * (‖Δ.b‖ * ‖Δ.c‖) ≤ ‖Δ.b‖ ^ 2 + ‖Δ.c‖ ^ 2 := by
        nlinarith [sq_nonneg (‖Δ.b‖ - ‖Δ.c‖)]
      unfold Traceless2C.frobSq
      rw [← Complex.sq_norm, ← Complex.sq_norm, ← Complex.sq_norm]
      linarith [sq_nonneg ‖Δ.p‖, mul_nonneg (norm_nonneg Δ.b) (norm_nonneg Δ.c)]
    exact h1.trans (h2.trans hΔ_sq)
  have heq76 : 1 + r ^ 2 ≤ ξ * (2 * U.frobNorm + ξ) := by
    have htri := norm_add_le (2 * U.p * Δ.p + U.b * Δ.c + U.c * Δ.b) (Δ.p ^ 2 + Δ.b * Δ.c)
    rw [← hq_diff, hq_lhs] at htri
    have hUF_nn : 0 ≤ U.frobNorm := Real.sqrt_nonneg _
    have hmul_nn : 0 ≤ U.frobNorm * ξ := mul_nonneg hUF_nn hξ
    nlinarith
  refine ⟨heq76, ?_, ?_⟩
  · intro C' C_S δ M hC' hCS hδ hM hU_bd hξ_eq
    have h1r : 1 + r ^ 2 ≤ 2 * C' * ξ * r + ξ ^ 2 := by
      have hmul : ξ * (2 * U.frobNorm + ξ) ≤ ξ * (2 * (C' * r) + ξ) :=
        mul_le_mul_of_nonneg_left (by linarith) hξ
      linarith
    have ham : 2 * (C' * ξ) * r ≤ r ^ 2 / 2 + 2 * C' ^ 2 * ξ ^ 2 := by
      nlinarith [sq_nonneg (r - 2 * C' * ξ)]
    have hr_sq : r ^ 2 ≤ (2 + 4 * C' ^ 2) * ξ ^ 2 := by linarith
    have hr_le : r ≤ Real.sqrt (2 + 4 * C' ^ 2) * ξ := by
      have hsq : r ^ 2 ≤ (Real.sqrt (2 + 4 * C' ^ 2) * ξ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        exact hr_sq
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hr, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hξ)] at hrt
    have hT_tri : T.frobNorm ≤ U.frobNorm + Δ.frobNorm := by
      have hrew : T.toMat = fun i j => U.toMat i j + Δ.toMat i j := by
        funext i j; rw [← hΔ_eq]; ring
      have hfn := frobNorm2C_add_le U.toMat Δ.toMat
      rw [← hrew] at hfn
      unfold Traceless2C.frobNorm
      rw [T.frobSq_eq_frobSq2C, U.frobSq_eq_frobSq2C, Δ.frobSq_eq_frobSq2C]
      exact hfn
    calc
      T.frobNorm ≤ U.frobNorm + Δ.frobNorm := hT_tri
      _ ≤ C' * r + ξ := add_le_add hU_bd hΔ_norm
      _ ≤ C' * (Real.sqrt (2 + 4 * C' ^ 2) * ξ) + ξ := by
          linarith [mul_le_mul_of_nonneg_left hr_le hC']
      _ = (C' * Real.sqrt (2 + 4 * C' ^ 2) + 1) * C_S * δ * M := by
          rw [hξ_eq]; ring
  · intro C_S δ M hCS hδ0 hδ1 hM hU_bd hξ_eq
    have hr_sq : 0 ≤ r ^ 2 := sq_nonneg r
    have h1 : 1 ≤ ξ * (2 * (M + ξ) + ξ) := by
      have hmul : ξ * (2 * U.frobNorm + ξ) ≤ ξ * (2 * (M + ξ) + ξ) :=
        mul_le_mul_of_nonneg_left (by linarith) hξ
      linarith
    have hrew : ξ * (2 * (M + ξ) + ξ) = 2 * C_S * δ * M ^ 2 + 3 * C_S ^ 2 * δ ^ 2 * M ^ 2 := by
      rw [hξ_eq]; ring
    have hδ_sq : δ ^ 2 ≤ δ := by nlinarith
    have hterm : 3 * C_S ^ 2 * δ ^ 2 * M ^ 2 ≤ 3 * C_S ^ 2 * δ * M ^ 2 := by
      have h0 : 0 ≤ 3 * C_S ^ 2 * M ^ 2 := by positivity
      nlinarith
    linarith

/-- Recursive peeling complexity `nu` tree for Claim I15:
- `term`: normalizable component with `ν = 0`
- `empty`: unnormalizable component whose maximal nilpotent removal empties it (`ν = 1/2`)
- `step sub`: unnormalizable component leaving a remainder `sub` (`ν = 1 + sub.nu`). -/
inductive PeelTree : Type where
  | term
  | empty
  | step (sub : PeelTree)

/-- Sharp blowup exponent `ν` of a peeling tree. -/
noncomputable def PeelTree.nu : PeelTree → ℝ
  | .term => 0
  | .empty => 1 / 2
  | .step sub => 1 + sub.nu

lemma PeelTree.nu_nonneg (t : PeelTree) : 0 ≤ t.nu := by
  induction t with
  | term => unfold PeelTree.nu; norm_num
  | empty => unfold PeelTree.nu; norm_num
  | step sub ih => unfold PeelTree.nu; linarith

/-- **Claim I15 (Equations 74-75, Recursive Gain Blowup Law `Γ_X(δ) ≍ δ^{-ν}`)**:
1. Upper bound: From an `(O(h), O(h^{-ν}))` approximation path (`‖Y(h) - X‖ ≤ C_X h`,
   `max_f ‖T_f(h)‖ ≤ C_T h^{-ν}`), `Γ_X(δ) ≤ C_up * δ^{-ν}` for all `0 < δ ≤ 1 + C_X`.
2. Lower bound: Any recursive peeling hierarchy obeying `(76)-(77)` (`M_sub ≤ C_step * δ * M` and
   terminal/empty base bound) forces `c_low * δ^{-ν} ≤ max_f ‖T_f‖_F` for every `δ`-fit. -/
theorem i15_recursive_gain_law (t : PeelTree) :
    (∀ (C_X C_T : ℝ) (distOf : ℝ → ℝ) (normOf : ℝ → ℝ),
      0 ≤ C_X → 0 < C_T →
      (∀ h : ℝ, 0 < h → h ≤ 1 → distOf h ≤ C_X * h ∧ normOf h ≤ C_T * h ^ (-t.nu)) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 + C_X →
        let h := δ / (1 + C_X)
        distOf h ≤ δ ∧ normOf h ≤ (C_T * (1 + C_X) ^ t.nu) * δ ^ (-t.nu)) ∧
    (∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ (M : PeelTree → ℝ), (∀ s, 0 ≤ M s) →
        (M .term ≥ 1) →
        (∃ c_e : ℝ, 0 < c_e ∧ M .empty ≥ c_e * δ ^ (-(1 / 2 : ℝ))) →
        (∀ s, ∃ C_s : ℝ, 0 < C_s ∧ M s ≤ C_s * δ * M (.step s)) →
        ∃ c_low : ℝ, 0 < c_low ∧ c_low * δ ^ (-t.nu) ≤ M t) := by
  refine ⟨?_, ?_⟩
  · intro C_X C_T distOf normOf hCX hCT hpath δ hδ0 hδ1 h
    have h1CX_pos : 0 < 1 + C_X := by linarith
    have hh0 : 0 < h := div_pos hδ0 h1CX_pos
    have hh1 : h ≤ 1 := (div_le_one h1CX_pos).mpr hδ1
    obtain ⟨hd, hn⟩ := hpath h hh0 hh1
    refine ⟨hd.trans ?_, hn.trans ?_⟩
    · have h1 : C_X * h = (C_X / (1 + C_X)) * δ := by unfold h; ring
      rw [h1]
      have hfrac : C_X / (1 + C_X) ≤ 1 := (div_le_one h1CX_pos).mpr (by linarith)
      nlinarith
    · have hrpow : h ^ (-t.nu) = (1 + C_X) ^ t.nu * δ ^ (-t.nu) := by
        unfold h
        rw [Real.rpow_neg hh0.le, Real.div_rpow hδ0.le h1CX_pos.le, inv_div,
          Real.rpow_neg hδ0.le, div_eq_mul_inv, mul_comm]
      rw [hrpow]
      linarith
  · intro δ hδ0 _ M _ hterm ⟨c_e, hc_e, hempty⟩ hstep
    induction t with
    | term =>
        refine ⟨1, zero_lt_one, ?_⟩
        unfold PeelTree.nu
        rw [neg_zero, Real.rpow_zero, mul_one]
        exact hterm
    | empty =>
        refine ⟨c_e, hc_e, ?_⟩
        unfold PeelTree.nu
        exact hempty
    | step sub ih =>
        obtain ⟨c_sub, hc_sub, hsub_bd⟩ := ih
        obtain ⟨C_s, hCs, hs_bd⟩ := hstep sub
        refine ⟨c_sub / C_s, div_pos hc_sub hCs, ?_⟩
        unfold PeelTree.nu
        have hexp : -(1 + sub.nu) = -1 + (-sub.nu) := by ring
        rw [hexp, Real.rpow_add hδ0, Real.rpow_neg_one]
        have hmul := mul_le_mul_of_nonneg_left (hsub_bd.trans hs_bd) (inv_pos.mpr hCs).le
        have h1 : (c_sub / C_s) * (δ⁻¹ * δ ^ (-sub.nu)) =
            C_s⁻¹ * (c_sub * δ ^ (-sub.nu)) * δ⁻¹ := by ring
        have h2 : C_s⁻¹ * (C_s * δ * M (.step sub)) * δ⁻¹ = M (.step sub) := by
          field_simp [hCs.ne', hδ0.ne']
        have hle : C_s⁻¹ * (c_sub * δ ^ (-sub.nu)) * δ⁻¹ ≤
            C_s⁻¹ * (C_s * δ * M (.step sub)) * δ⁻¹ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hsub_bd.trans hs_bd) (inv_pos.mpr hCs).le)
            (inv_pos.mpr hδ0).le
        linarith

/-- Standard CAF edge matrix `e₁ e₂ᴴ = (0, 1; 0, 0)`. -/
def cafEdgeMat : Fin 2 → Fin 2 → ℂ :=
  mat2C 0 1 0 0

/-- Final CAF edge matrix `e₁ (e₁ + e₂)ᴴ = (1, 1; 0, 0)` for integer-exponent family. -/
def cafLastIntMat : Fin 2 → Fin 2 → ℂ :=
  mat2C 1 1 0 0

/-- Self fourth-order tensor `∑_{j=1}^4 W_j` (`1` iff exactly one index equals `1`). -/
def selfFourHalf : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ
  | 1, 0, 0, 0 => 1
  | 0, 1, 0, 0 => 1
  | 0, 0, 1, 0 => 1
  | 0, 0, 0, 1 => 1
  | _, _, _, _ => 0

/-- Self fourth-order tensor `V + e₂^{⊗4}` (`1` iff all 4 indices match `0` or all `1`). -/
def selfFourInt : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ
  | 0, 0, 0, 0 => 1
  | 1, 1, 1, 1 => 1
  | _, _, _, _ => 0

/-- Explicit sharp family `m + 1/2` (`m : ℕ`) on `m + 1` vertices: path of `m` blocks `e₁ e₂ᴴ`
and `selfFourHalf` at vertex `m`. -/
def sharpHalfFamily (m : ℕ) : WhitenedList (m + 1) m 1 where
  b2 k := ⟨⟨k.1, by omega⟩, ⟨k.1 + 1, by omega⟩, cafEdgeMat⟩
  b4 _ := ⟨⟨m, by omega⟩, ⟨m, by omega⟩, ⟨m, by omega⟩, ⟨m, by omega⟩, selfFourHalf⟩

/-- Explicit sharp integer family `m` (`m ≥ 1`) on `m + 1` vertices: `m - 1` blocks `e₁ e₂ᴴ`, final
block `e₁ (e₁ + e₂)ᴴ`, and `selfFourInt` at vertex `m`. -/
def sharpIntFamily (m : ℕ) (_hm : 1 ≤ m) : WhitenedList (m + 1) m 1 where
  b2 k :=
    let mat := if k.1 + 1 = m then cafLastIntMat else cafEdgeMat
    ⟨⟨k.1, by omega⟩, ⟨k.1 + 1, by omega⟩, mat⟩
  b4 _ := ⟨⟨m, by omega⟩, ⟨m, by omega⟩, ⟨m, by omega⟩, ⟨m, by omega⟩, selfFourInt⟩

/-- Helper: Cauchy-Schwarz entrywise bound `‖A i j‖ ≤ frobNorm2C A`. -/
lemma norm_entry_le_frobNorm2C (A : Fin 2 → Fin 2 → ℂ) (i j : Fin 2) :
    ‖A i j‖ ≤ frobNorm2C A := by
  have hsq : Complex.normSq (A i j) ≤ frobSq2C A := by
    unfold frobSq2C
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one j with rfl | rfl <;>
      linarith [Complex.normSq_nonneg (A 0 0), Complex.normSq_nonneg (A 0 1),
        Complex.normSq_nonneg (A 1 0), Complex.normSq_nonneg (A 1 1)]
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)] at hrt

/-- Helper: entrywise bound `‖Z i₁ i₂ p₁ p₂‖ ≤ Real.sqrt (frobSq4 Z)`. -/
lemma norm_entry_le_frobNorm4 (Z : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) (i₁ i₂ p₁ p₂ : Fin 2) :
    ‖Z i₁ i₂ p₁ p₂‖ ≤ Real.sqrt (frobSq4 Z) := by
  have h4 : ∑ x : Fin 2, ∑ y : Fin 2, ∑ z : Fin 2, ∑ w : Fin 2, Complex.normSq (Z x y z w) ≥
      Complex.normSq (Z i₁ i₂ p₁ p₂) := by
    have h1 := Finset.single_le_sum
      (f := fun x : Fin 2 => ∑ y : Fin 2, ∑ z : Fin 2, ∑ w : Fin 2, Complex.normSq (Z x y z w))
      (fun x _ => Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
          Complex.normSq_nonneg _)))) (Finset.mem_univ i₁)
    have h2 := Finset.single_le_sum
      (f := fun y : Fin 2 => ∑ z : Fin 2, ∑ w : Fin 2, Complex.normSq (Z i₁ y z w))
      (fun y _ => Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))) (Finset.mem_univ i₂)
    have h3 := Finset.single_le_sum
      (f := fun z : Fin 2 => ∑ w : Fin 2, Complex.normSq (Z i₁ i₂ z w))
      (fun z _ => Finset.sum_nonneg (fun _ _ =>
        Complex.normSq_nonneg _)) (Finset.mem_univ p₁)
    have h4' := Finset.single_le_sum
      (f := fun w : Fin 2 => Complex.normSq (Z i₁ i₂ p₁ w))
      (fun w _ => Complex.normSq_nonneg (Z i₁ i₂ p₁ w)) (Finset.mem_univ p₂)
    exact h4'.trans (h3.trans (h2.trans h1))
  have hrt := Real.sqrt_le_sqrt h4
  rwa [← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)] at hrt

/-- **Claim I15 (Sharp Half-Integer `m + 1/2` Family for Every `m : ℕ`)**:
For every `m : ℕ`, `sharpHalfFamily m` achieves exact blowup exponent `ν = m + 1/2`:
1. Self fourth-order kernel at `{m}` forces `T_m = t E₁₂` (`p_m = c_m = 0, Im(b_m) = 0`).
2. Sharp upper bound: explicit compatible `δ`-fit via `v_k^±(h) = e₁ ± h^{m + 1/2 - k} e₂`
   gives `stackNorm ≤ √(m + 4) * h` and `‖T_0‖_F ≤ √2 * h^{-(m + 1/2)}`.
3. Sharp lower bound: for any `δ`-fit `Y` (`0 < δ ≤ 1`, `‖Y - sharpHalfFamily m‖_stack ≤ δ`)
   and any normalized tuple `T` compatible with `Y`, `∃ c > 0` (explicit in `m`) such that
   `c * δ^{-(m + 1/2)} ≤ √(∑_k ‖T_k‖_F²)`. -/
theorem i15_sharp_half_integer_family (m : ℕ) :
    let e₁ : Fin 2 → ℂ := fun i => match i with | 0 => 1 | 1 => 0
    let e₂ : Fin 2 → ℂ := fun i => match i with | 0 => 0 | 1 => 1
    (∀ T : Fin (m + 1) → Traceless2C,
      InKerA (fun f => f = ⟨m, Nat.lt_succ_self m⟩) (sharpHalfFamily m) T →
      (T ⟨m, Nat.lt_succ_self m⟩).p = 0 ∧ (T ⟨m, Nat.lt_succ_self m⟩).c = 0 ∧
      ((T ⟨m, Nat.lt_succ_self m⟩).b).im = 0) ∧
    (∀ h : ℝ, 0 < h → h ≤ 1 →
      let Tfn : Fin (m + 1) → Traceless2C := fun k =>
        ⟨0, ((h ^ (-((m : ℝ) + 1 / 2 - (k.1 : ℝ))) : ℝ) : ℂ),
            ((h ^ (((m : ℝ) + 1 / 2 - (k.1 : ℝ))) : ℝ) : ℂ)⟩
      let Yh : WhitenedList (m + 1) m 1 :=
        { b2 := fun k => ⟨((sharpHalfFamily m).b2 k).fPos, ((sharpHalfFamily m).b2 k).fNeg,
            mat2C 0 1 (h : ℂ) 0⟩
          b4 := fun k => ⟨((sharpHalfFamily m).b4 k).f₁, ((sharpHalfFamily m).b4 k).f₂,
            ((sharpHalfFamily m).b4 k).g₁, ((sharpHalfFamily m).b4 k).g₂,
            fun i₁ i₂ p₁ p₂ =>
              let vp : Fin 2 → ℂ := fun t => e₁ t + ((h ^ (1 / 2 : ℝ) : ℝ) : ℂ) * e₂ t
              let vm : Fin 2 → ℂ := fun t => e₁ t - ((h ^ (1 / 2 : ℝ) : ℝ) : ℂ) * e₂ t
              let Vp := vp i₁ * vp i₂ * starRingEnd ℂ (vp p₁) * starRingEnd ℂ (vp p₂)
              let Vm := vm i₁ * vm i₂ * starRingEnd ℂ (vm p₁) * starRingEnd ℂ (vm p₂)
              (Vp - Vm) / (2 * ((h ^ (1 / 2 : ℝ) : ℝ) : ℂ))⟩ }
      (∀ k : Fin (m + 1), (Tfn k).q = 1) ∧
      InKerA (fun _ => True) Yh Tfn ∧
      stackNorm (subList Yh (sharpHalfFamily m)) ≤ Real.sqrt ((m : ℝ) + 4) * h ∧
      (Tfn ⟨0, Nat.zero_lt_succ m⟩).frobSq ≤ 2 * h ^ (-(2 * ((m : ℝ) + 1 / 2)))) ∧
    (∃ c_low : ℝ, 0 < c_low ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ (Y : WhitenedList (m + 1) m 1) (T : Fin (m + 1) → Traceless2C),
        (∀ k, (Y.b2 k).fPos = ((sharpHalfFamily m).b2 k).fPos ∧
          (Y.b2 k).fNeg = ((sharpHalfFamily m).b2 k).fNeg) →
        (∀ k, (Y.b4 k).f₁ = ((sharpHalfFamily m).b4 k).f₁ ∧
          (Y.b4 k).f₂ = ((sharpHalfFamily m).b4 k).f₂ ∧
          (Y.b4 k).g₁ = ((sharpHalfFamily m).b4 k).g₁ ∧
          (Y.b4 k).g₂ = ((sharpHalfFamily m).b4 k).g₂) →
        stackNorm (subList Y (sharpHalfFamily m)) ≤ δ →
        IsCompatibleS (fun _ => True) Y T →
        c_low * δ ^ (-((m : ℝ) + 1 / 2)) ≤ Real.sqrt (∑ k : Fin (m + 1), (T k).frobSq)) := by
  intro e₁ e₂
  refine ⟨?_, ?_, ?_⟩
  · intro T hker
    let f_m : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have hm01 := hker.2 0 0 1 (by decide) rfl rfl
    have hm02 := hker.2 0 0 2 (by decide) rfl rfl
    have hc_eq := congrFun (congrFun (congrFun (congrFun hm01 1) 0) 1) 0
    have hp_eq := congrFun (congrFun (congrFun (congrFun hm01 0) 1) 0) 0
    have hb_eq := congrFun (congrFun (congrFun (congrFun hm02 0) 0) 0) 0
    unfold actBlock4Slot actLeg1 actLeg2 actLeg3Conj Traceless2C.toMat sharpHalfFamily
      selfFourHalf Block4.slotVertex mat2C at hc_eq hp_eq hb_eq
    simp only [Fin.sum_univ_two, Fin.isValue, mul_one, mul_zero, add_zero, zero_add]
      at hc_eq hp_eq hb_eq
    have hc0 : (T f_m).c = 0 := hc_eq
    have hp0 : (T f_m).p = 0 := by
      have h2p : 2 * (T f_m).p = 0 := by linear_combination hp_eq
      exact (mul_eq_zero.mp h2p).resolve_left (by norm_num)
    have hconj_b : starRingEnd ℂ (T f_m).b = (T f_m).b := hb_eq.symm
    have him : ((T f_m).b).im = 0 := by
      have him_eq := congrArg Complex.im hconj_b
      rw [Complex.conj_im] at him_eq
      linarith
    exact ⟨hp0, hc0, him⟩
  · intro h hh0 hh1 Tfn Yh
    have hha_pos : ∀ e : ℝ, 0 < h ^ e := fun e => Real.rpow_pos_of_pos hh0 e
    have hq_ok : ∀ k : Fin (m + 1), (Tfn k).q = 1 := fun k => by
      unfold Tfn Traceless2C.q
      rw [zero_pow (by omega), zero_add, ← Complex.ofReal_mul, ← Real.rpow_add hh0]
      simp only [neg_add_cancel, Real.rpow_zero, Complex.ofReal_one]
    have hker_ok : InKerA (fun _ => True) Yh Tfn := by
      refine ⟨fun k _ _ => ?_, fun k j₁ j₂ hj _ _ => ?_⟩
      · rw [mat2C_eq_iff]
        unfold Yh sharpHalfFamily Tfn Traceless2C.toMat adjoint2C cMatMul mat2C
        dsimp only
        simp only [Fin.sum_univ_two, Fin.isValue, Complex.conj_ofReal, map_zero, neg_zero,
          mul_zero, zero_mul, add_zero, zero_add]
        have he1 : -((m : ℝ) + 1 / 2 - ((k.1 + 1 : ℕ) : ℝ)) =
            -((m : ℝ) + 1 / 2 - (k.1 : ℝ)) + 1 := by push_cast; ring
        have he2 : ((m : ℝ) + 1 / 2 - (k.1 : ℝ)) =
            ((m : ℝ) + 1 / 2 - ((k.1 + 1 : ℕ) : ℝ)) + 1 := by push_cast; ring
        refine ⟨?_, trivial, trivial, ?_⟩
        · rw [he1, Real.rpow_add hh0, Real.rpow_one, Complex.ofReal_mul]; ring
        · rw [he2, Real.rpow_add hh0, Real.rpow_one, Complex.ofReal_mul]; ring
      · have hk0 : k = 0 := Fin.ext (by omega)
        subst hk0
        let f_m : Fin (m + 1) := ⟨m, by omega⟩
        have htm_eq : Tfn f_m =
            ⟨0, ((h ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ), ((h ^ (1 / 2 : ℝ) : ℝ) : ℂ)⟩ := by
          unfold Tfn f_m
          have he : (m : ℝ) + 1 / 2 - (m : ℝ) = 1 / 2 := by ring
          rw [he]
        let v_fn : ℝ → Fin 2 → ℂ :=
          fun s t => e₁ t + ((s * h ^ (1 / 2 : ℝ) : ℝ) : ℂ) * e₂ t
        let V_fn : ℝ → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ := fun s i₁ i₂ p₁ p₂ =>
          v_fn s i₁ * v_fn s i₂ * starRingEnd ℂ (v_fn s p₁) * starRingEnd ℂ (v_fn s p₂)
        have hT_eig : ∀ (s : ℝ), s = 1 ∨ s = -1 →
            mulVec2C (Tfn f_m).toMat (v_fn s) = fun t => (s : ℂ) * v_fn s t := by
          intro s hs
          rw [htm_eq, vec2C_eq_iff]
          unfold mulVec2C Traceless2C.toMat v_fn e₁ e₂ mat2C
          dsimp only
          have hs2 : (s : ℂ) ^ 2 = 1 := by
            rcases hs with rfl | rfl <;> norm_num
          have hpow_id : (h ^ (-(1 / 2 : ℝ)) : ℝ) * (h ^ (1 / 2 : ℝ) : ℝ) = 1 := by
            rw [← Real.rpow_add hh0, neg_add_cancel, Real.rpow_zero]
          refine ⟨?_, ?_⟩
          · simp only [zero_add, mul_one, mul_zero, add_zero]
            rw [Complex.ofReal_mul]
            calc
              ((h ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((s : ℂ) * ((h ^ (1 / 2 : ℝ) : ℝ) : ℂ))
                  = (s : ℂ) *
                      (((h ^ (-(1 / 2 : ℝ)) : ℝ) * (h ^ (1 / 2 : ℝ) : ℝ) : ℝ) : ℂ) := by
                    rw [Complex.ofReal_mul]; ring
              _ = (s : ℂ) := by rw [hpow_id, Complex.ofReal_one, mul_one]
          · simp only [mul_one, mul_zero, neg_zero, zero_mul, add_zero, zero_add]
            rw [Complex.ofReal_mul, ← mul_assoc, ← sq, hs2, one_mul]
        have hact_v : ∀ (s : ℝ), s = 1 ∨ s = -1 → ∀ j : Fin 4,
            actBlock4Slot j (Tfn f_m).toMat (V_fn s) =
              fun i₁ i₂ p₁ p₂ => (s : ℂ) * V_fn s i₁ i₂ p₁ p₂ := by
          intro s hs j
          have heig := hT_eig s hs
          have hconj_s : starRingEnd ℂ (s : ℂ) = (s : ℂ) := Complex.conj_ofReal s
          rcases fin4_eq j with rfl | rfl | rfl | rfl
          · funext i₁ i₂ p₁ p₂; unfold actBlock4Slot actLeg1 V_fn
            have hp := congrFun heig i₁; unfold mulVec2C at hp
            simp only [Fin.sum_univ_two, Fin.isValue] at hp ⊢
            linear_combination
              (v_fn s i₂ * starRingEnd ℂ (v_fn s p₁) * starRingEnd ℂ (v_fn s p₂)) * hp
          · funext i₁ i₂ p₁ p₂; unfold actBlock4Slot actLeg2 V_fn
            have hp := congrFun heig i₂; unfold mulVec2C at hp
            simp only [Fin.sum_univ_two, Fin.isValue] at hp ⊢
            linear_combination
              (v_fn s i₁ * starRingEnd ℂ (v_fn s p₁) * starRingEnd ℂ (v_fn s p₂)) * hp
          · funext i₁ i₂ p₁ p₂; unfold actBlock4Slot actLeg3Conj V_fn
            have hp := congrArg (starRingEnd ℂ) (congrFun heig p₁)
            unfold mulVec2C at hp
            simp only [Fin.sum_univ_two, Fin.isValue, map_add, map_mul, hconj_s] at hp ⊢
            linear_combination (v_fn s i₁ * v_fn s i₂ * starRingEnd ℂ (v_fn s p₂)) * hp
          · funext i₁ i₂ p₁ p₂; unfold actBlock4Slot actLeg4Conj V_fn
            have hp := congrArg (starRingEnd ℂ) (congrFun heig p₂)
            unfold mulVec2C at hp
            simp only [Fin.sum_univ_two, Fin.isValue, map_add, map_mul, hconj_s] at hp ⊢
            linear_combination (v_fn s i₁ * v_fn s i₂ * starRingEnd ℂ (v_fn s p₁)) * hp
        have hact_X : ∀ j : Fin 4,
            actBlock4Slot j (Tfn ((Yh.b4 0).slotVertex j)).toMat (Yh.b4 0).val =
            fun i₁ i₂ p₁ p₂ => (V_fn 1 i₁ i₂ p₁ p₂ + V_fn (-1) i₁ i₂ p₁ p₂) /
              (2 * ((h ^ (1 / 2 : ℝ) : ℝ) : ℂ)) := by
          intro j
          have hv : (Yh.b4 0).slotVertex j = f_m := by
            unfold Yh sharpHalfFamily Block4.slotVertex f_m
            rcases fin4_eq j with rfl | rfl | rfl | rfl <;> rfl
          rw [hv]
          have hp := hact_v 1 (Or.inl rfl) j
          have hm := hact_v (-1) (Or.inr rfl) j
          funext i₁ i₂ p₁ p₂
          have hp_ij := congrFun (congrFun (congrFun (congrFun hp i₁) i₂) p₁) p₂
          have hm_ij := congrFun (congrFun (congrFun (congrFun hm i₁) i₂) p₁) p₂
          have hlin : actBlock4Slot j (Tfn f_m).toMat (Yh.b4 0).val i₁ i₂ p₁ p₂ =
              (actBlock4Slot j (Tfn f_m).toMat (V_fn 1) i₁ i₂ p₁ p₂ -
                actBlock4Slot j (Tfn f_m).toMat (V_fn (-1)) i₁ i₂ p₁ p₂) /
                (2 * ((h ^ (1 / 2 : ℝ) : ℝ) : ℂ)) := by
            unfold Yh V_fn v_fn
            rcases fin4_eq j with rfl | rfl | rfl | rfl
            · unfold actBlock4Slot actLeg1
              simp only [Fin.sum_univ_two, Fin.isValue, one_mul, neg_one_mul, Complex.ofReal_neg,
                map_add, map_sub, map_mul, map_neg]
              ring
            · unfold actBlock4Slot actLeg2
              simp only [Fin.sum_univ_two, Fin.isValue, one_mul, neg_one_mul, Complex.ofReal_neg,
                map_add, map_sub, map_mul, map_neg]
              ring
            · unfold actBlock4Slot actLeg3Conj
              simp only [Fin.sum_univ_two, Fin.isValue, one_mul, neg_one_mul, Complex.ofReal_neg,
                map_add, map_sub, map_mul, map_neg]
              ring
            · unfold actBlock4Slot actLeg4Conj
              simp only [Fin.sum_univ_two, Fin.isValue, one_mul, neg_one_mul, Complex.ofReal_neg,
                map_add, map_sub, map_mul, map_neg]
              ring
          rw [hlin, hp_ij, hm_ij]
          simp only [Complex.ofReal_one, Complex.ofReal_neg]
          ring
        rw [hact_X j₁, hact_X j₂]
    have hnorm_bd : stackNorm (subList Yh (sharpHalfFamily m)) ≤ Real.sqrt ((m : ℝ) + 4) * h := by
      unfold stackNorm
      have hrt : Real.sqrt ((m : ℝ) + 4) * h = Real.sqrt (((m : ℝ) + 4) * h ^ 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hh0.le]
      rw [hrt]
      apply Real.sqrt_le_sqrt
      unfold stackSqNorm subList
      have hb2_eq : ∑ k : Fin m, frobSq2C (fun i j =>
          ((Yh.b2 k).val i j - ((sharpHalfFamily m).b2 k).val i j)) = (m : ℝ) * h ^ 2 := by
        have hterm : ∀ k : Fin m, frobSq2C (fun i j =>
            (Yh.b2 k).val i j - ((sharpHalfFamily m).b2 k).val i j) = h ^ 2 := fun k => by
          unfold Yh sharpHalfFamily cafEdgeMat frobSq2C mat2C
          simp only [sub_self, sub_zero, Complex.normSq_zero, Complex.normSq_ofReal, zero_add,
            add_zero, sq]
        rw [Finset.sum_congr rfl (fun k _ => hterm k)]
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hb4_eq : ∑ k : Fin 1, frobSq4 (fun i₁ i₂ p₁ p₂ =>
          (Yh.b4 k).val i₁ i₂ p₁ p₂ - ((sharpHalfFamily m).b4 k).val i₁ i₂ p₁ p₂) = 4 * h ^ 2 := by
        rw [Fin.sum_univ_one]
        have hha_ne : ((h ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (hha_pos _).ne'
        have hpow3 : (h ^ (1 / 2 : ℝ)) ^ 3 / h ^ (1 / 2 : ℝ) = h := by
          have hs : (h ^ (1 / 2 : ℝ)) ^ 2 = h := by
            rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hh0.le]
          calc
            (h ^ (1 / 2 : ℝ)) ^ 3 / h ^ (1 / 2 : ℝ) = (h ^ (1 / 2 : ℝ)) ^ 2 := by
              rw [pow_succ, mul_div_cancel_right₀ _ (hha_pos _).ne']
            _ = h := hs
        have hval_diff : ∀ i₁ i₂ p₁ p₂ : Fin 2,
            Complex.normSq
              ((Yh.b4 0).val i₁ i₂ p₁ p₂ - ((sharpHalfFamily m).b4 0).val i₁ i₂ p₁ p₂) =
              if (i₁.1 + i₂.1 + p₁.1 + p₂.1 = 3) then h ^ 2 else 0 := by
          intro i₁ i₂ p₁ p₂
          unfold Yh sharpHalfFamily e₁ e₂
          dsimp only
          rcases fin2_eq_zero_or_one i₁ with rfl | rfl <;>
            rcases fin2_eq_zero_or_one i₂ with rfl | rfl <;>
            rcases fin2_eq_zero_or_one p₁ with rfl | rfl <;>
            rcases fin2_eq_zero_or_one p₂ with rfl | rfl <;>
            · unfold selfFourHalf
              dsimp only
              simp only [mul_one, one_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub,
                map_one, map_neg, Complex.conj_ofReal]
              first
              | (have h0 : ((1 - 1 : ℂ) / (2 * ((h ^ (1 / 2 : ℝ) : ℝ) : ℂ))) = 0 := by ring
                 rw [h0, Complex.normSq_zero]; simp only [OfNat.zero_ne_ofNat, ite_false])
               | (have h1e : ((((h ^ (1 / 2 : ℝ) : ℝ) : ℂ) - -((h ^ (1 / 2 : ℝ) : ℝ) : ℂ)) /
                    (2 * ((h ^ (1 / 2 : ℝ) : ℝ) : ℂ))) - 1 = 0 := by
                    rw [sub_neg_eq_add, ← two_mul]
                    rw [div_self (mul_ne_zero (by norm_num) hha_ne), sub_self]
                  rw [h1e, Complex.normSq_zero]; simp only [Nat.reduceAdd, OfNat.one_ne_ofNat,
                    ite_false])
               | (have h2e : ((((h ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((h ^ (1 / 2 : ℝ) : ℝ) : ℂ) -
                    (-((h ^ (1 / 2 : ℝ) : ℝ) : ℂ)) * (-((h ^ (1 / 2 : ℝ) : ℝ) : ℂ))) /
                    (2 * ((h ^ (1 / 2 : ℝ) : ℝ) : ℂ))) = 0 := by ring
                  rw [h2e, Complex.normSq_zero]; simp only [Nat.reduceAdd, Nat.reduceEqDiff,
                    ite_false])
               | (have h3e : ((((h ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((h ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
                    ((h ^ (1 / 2 : ℝ) : ℝ) : ℂ) -
                    (-((h ^ (1 / 2 : ℝ) : ℝ) : ℂ)) * (-((h ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
                    (-((h ^ (1 / 2 : ℝ) : ℝ) : ℂ))) /
                    (2 * ((h ^ (1 / 2 : ℝ) : ℝ) : ℂ))) = (h : ℂ) := by
                    have h3r : ((h ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ 3 /
                        ((h ^ (1 / 2 : ℝ) : ℝ) : ℂ) = (h : ℂ) := by
                      norm_cast; exact hpow3
                    calc
                      _ = ((h ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ 3 / ((h ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
                        field_simp [hha_ne]; ring
                      _ = (h : ℂ) := h3r
                  rw [h3e, Complex.normSq_ofReal, sq]
                  simp only [Nat.reduceAdd, ite_true])
               | (have h4e : ((((h ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((h ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
                    ((h ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((h ^ (1 / 2 : ℝ) : ℝ) : ℂ) -
                    (-((h ^ (1 / 2 : ℝ) : ℝ) : ℂ)) * (-((h ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
                    (-((h ^ (1 / 2 : ℝ) : ℝ) : ℂ)) * (-((h ^ (1 / 2 : ℝ) : ℝ) : ℂ))) /
                    (2 * ((h ^ (1 / 2 : ℝ) : ℝ) : ℂ))) = 0 := by ring
                  rw [h4e, Complex.normSq_zero]; simp only [Nat.reduceAdd, Nat.reduceEqDiff,
                    ite_false])
        unfold frobSq4
        simp only [Fin.sum_univ_two, Fin.isValue, hval_diff]
        norm_num
        ring
      rw [hb2_eq, hb4_eq]; ring_nf; exact le_refl _
    have hfrob_bd : (Tfn ⟨0, Nat.zero_lt_succ m⟩).frobSq ≤ 2 * h ^ (-(2 * ((m : ℝ) + 1 / 2))) := by
      unfold Tfn Traceless2C.frobSq
      simp only [Complex.normSq_zero, mul_zero, zero_add, Nat.cast_zero, sub_zero,
        Complex.normSq_ofReal]
      have hb_sq : h ^ (-((m : ℝ) + 1 / 2)) * h ^ (-((m : ℝ) + 1 / 2)) =
          h ^ (-(2 * ((m : ℝ) + 1 / 2))) := by
        rw [← Real.rpow_add hh0]; ring_nf
      have hc_sq : h ^ ((m : ℝ) + 1 / 2) * h ^ ((m : ℝ) + 1 / 2) ≤
          h ^ (-(2 * ((m : ℝ) + 1 / 2))) := by
        rw [← Real.rpow_add hh0]
        apply Real.rpow_le_rpow_of_exponent_ge hh0 hh1
        linarith
      linarith
    exact ⟨hq_ok, hker_ok, hnorm_bd, hfrob_bd⟩
  -- Part 3: Sharp lower bound `c_low * δ^{-(m + 1/2)} ≤ √(∑ (T k).frobSq)`
  · let C_p : ℝ := 2 * (m : ℝ) + 2
    let C_step : ℝ := Real.sqrt (((m : ℝ) + 1) * (2 * C_p ^ 2 + 20))
    have hCs_pos : 0 < C_step := by unfold C_step; exact Real.sqrt_pos.mpr (by positivity)
    let c_low : ℝ := (1 / Real.sqrt 8) / C_step ^ m
    refine ⟨c_low, div_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
      (pow_pos hCs_pos m), ?_⟩
    intro δ hδ0 hδ1 Y T hY2 hY4 hdist ⟨hker, hq⟩
    have hb2_err : ∀ k : Fin m, frobNorm2C (fun i j => (Y.b2 k).val i j - cafEdgeMat i j) ≤ δ := by
      intro k
      have hsq : frobSq2C (fun i j => (Y.b2 k).val i j - cafEdgeMat i j) ≤ δ ^ 2 := by
        have hle : frobSq2C (fun i j => (Y.b2 k).val i j - cafEdgeMat i j) ≤
            stackSqNorm (subList Y (sharpHalfFamily m)) := by
          unfold stackSqNorm subList sharpHalfFamily
          have hs := Finset.single_le_sum (f := fun j : Fin m =>
            frobSq2C (fun i l => (Y.b2 j).val i l - cafEdgeMat i l))
            (fun j _ => frobSq2C_nonneg (fun i l => (Y.b2 j).val i l - cafEdgeMat i l))
            (Finset.mem_univ k)
          have h4_nn : 0 ≤ ∑ j : Fin 1, frobSq4 (fun i₁ i₂ p₁ p₂ =>
              (Y.b4 j).val i₁ i₂ p₁ p₂ - selfFourHalf i₁ i₂ p₁ p₂) :=
            Finset.sum_nonneg (fun _ _ => by
              unfold frobSq4
              exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
                Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
                  Complex.normSq_nonneg _)))))
          linarith
        have hd_sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdist 2
        unfold stackNorm at hd_sq
        rw [Real.sq_sqrt (stackSqNorm_nonneg _)] at hd_sq
        exact hle.trans hd_sq
      unfold frobNorm2C
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hδ0.le] at hrt
    have hb4_err : Real.sqrt (frobSq4 (fun i₁ i₂ p₁ p₂ =>
        (Y.b4 0).val i₁ i₂ p₁ p₂ - selfFourHalf i₁ i₂ p₁ p₂)) ≤ δ := by
      have hsq : frobSq4 (fun i₁ i₂ p₁ p₂ => (Y.b4 0).val i₁ i₂ p₁ p₂ - selfFourHalf i₁ i₂ p₁ p₂) ≤
          δ ^ 2 := by
        have hle : frobSq4 (fun i₁ i₂ p₁ p₂ =>
            (Y.b4 0).val i₁ i₂ p₁ p₂ - selfFourHalf i₁ i₂ p₁ p₂) ≤
            stackSqNorm (subList Y (sharpHalfFamily m)) := by
          unfold stackSqNorm subList sharpHalfFamily
          have h2_nn : 0 ≤ ∑ k : Fin m, frobSq2C (fun i j =>
              (Y.b2 k).val i j - cafEdgeMat i j) :=
            Finset.sum_nonneg (fun _ _ => frobSq2C_nonneg _)
          rw [Fin.sum_univ_one]
          linarith
        have hd_sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdist 2
        unfold stackNorm at hd_sq
        rw [Real.sq_sqrt (stackSqNorm_nonneg _)] at hd_sq
        exact hle.trans hd_sq
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hδ0.le] at hrt
    let f_m : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have hm_self_bound : ‖(T f_m).p‖ ≤ 2 * δ * (T f_m).frobNorm ∧
        ‖(T f_m).c‖ ≤ 4 * δ * (T f_m).frobNorm := by
      have hact := hker.2 0 0 1 (by decide) trivial trivial
      have hslot0 : (Y.b4 0).slotVertex 0 = f_m := by
        unfold Block4.slotVertex; rw [(hY4 0).1]; rfl
      have hslot1 : (Y.b4 0).slotVertex 1 = f_m := by
        unfold Block4.slotVertex; rw [(hY4 0).2.1]; rfl
      rw [hslot0, hslot1] at hact
      let E4 : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ := fun i₁ i₂ p₁ p₂ =>
        (Y.b4 0).val i₁ i₂ p₁ p₂ - selfFourHalf i₁ i₂ p₁ p₂
      have hE4_norm : ∀ i₁ i₂ p₁ p₂, ‖E4 i₁ i₂ p₁ p₂‖ ≤ δ := fun i₁ i₂ p₁ p₂ =>
        (norm_entry_le_frobNorm4 E4 i₁ i₂ p₁ p₂).trans hb4_err
      have hcomp_diff : ∀ i₁ i₂ p₁ p₂ : Fin 2,
          actLeg1 (T f_m).toMat selfFourHalf i₁ i₂ p₁ p₂ -
            actLeg2 (T f_m).toMat selfFourHalf i₁ i₂ p₁ p₂ =
          actLeg2 (T f_m).toMat E4 i₁ i₂ p₁ p₂ - actLeg1 (T f_m).toMat E4 i₁ i₂ p₁ p₂ := by
        intro i₁ i₂ p₁ p₂
        have heq := congrFun (congrFun (congrFun (congrFun hact i₁) i₂) p₁) p₂
        unfold actBlock4Slot at heq
        unfold actLeg1 actLeg2 at heq ⊢
        unfold E4
        simp only [Fin.sum_univ_two, Fin.isValue] at heq ⊢
        linear_combination heq
      have hT_entry_le : ∀ i j, ‖(T f_m).toMat i j‖ ≤ (T f_m).frobNorm := fun i j => by
        unfold Traceless2C.frobNorm; rw [(T f_m).frobSq_eq_frobSq2C]
        exact norm_entry_le_frobNorm2C _ i j
      have hE_entry_le : ∀ i₁ i₂ p₁ p₂,
          ‖actLeg2 (T f_m).toMat E4 i₁ i₂ p₁ p₂ - actLeg1 (T f_m).toMat E4 i₁ i₂ p₁ p₂‖ ≤
            4 * δ * (T f_m).frobNorm := by
        intro i₁ i₂ p₁ p₂
        unfold actLeg2 actLeg1
        simp only [Fin.sum_univ_two, Fin.isValue]
        have b1 := mul_le_mul (hT_entry_le i₂ 0) (hE4_norm i₁ 0 p₁ p₂) (norm_nonneg _)
          (Real.sqrt_nonneg _)
        have b2 := mul_le_mul (hT_entry_le i₂ 1) (hE4_norm i₁ 1 p₁ p₂) (norm_nonneg _)
          (Real.sqrt_nonneg _)
        have b3 := mul_le_mul (hT_entry_le i₁ 0) (hE4_norm 0 i₂ p₁ p₂) (norm_nonneg _)
          (Real.sqrt_nonneg _)
        have b4 := mul_le_mul (hT_entry_le i₁ 1) (hE4_norm 1 i₂ p₁ p₂) (norm_nonneg _)
          (Real.sqrt_nonneg _)
        have ht1 : ‖(T f_m).toMat i₂ 0 * E4 i₁ 0 p₁ p₂ + (T f_m).toMat i₂ 1 * E4 i₁ 1 p₁ p₂ -
            ((T f_m).toMat i₁ 0 * E4 0 i₂ p₁ p₂ + (T f_m).toMat i₁ 1 * E4 1 i₂ p₁ p₂)‖ ≤
            ‖(T f_m).toMat i₂ 0‖ * ‖E4 i₁ 0 p₁ p₂‖ + ‖(T f_m).toMat i₂ 1‖ * ‖E4 i₁ 1 p₁ p₂‖ +
            ‖(T f_m).toMat i₁ 0‖ * ‖E4 0 i₂ p₁ p₂‖ + ‖(T f_m).toMat i₁ 1‖ * ‖E4 1 i₂ p₁ p₂‖ := by
          calc
            _ ≤ ‖(T f_m).toMat i₂ 0 * E4 i₁ 0 p₁ p₂ + (T f_m).toMat i₂ 1 * E4 i₁ 1 p₁ p₂‖ +
                ‖(T f_m).toMat i₁ 0 * E4 0 i₂ p₁ p₂ + (T f_m).toMat i₁ 1 * E4 1 i₂ p₁ p₂‖ :=
                  norm_sub_le _ _
            _ ≤ (‖(T f_m).toMat i₂ 0 * E4 i₁ 0 p₁ p₂‖ +
                  ‖(T f_m).toMat i₂ 1 * E4 i₁ 1 p₁ p₂‖) +
                (‖(T f_m).toMat i₁ 0 * E4 0 i₂ p₁ p₂‖ +
                  ‖(T f_m).toMat i₁ 1 * E4 1 i₂ p₁ p₂‖) :=
                  add_le_add (norm_add_le _ _) (norm_add_le _ _)
            _ = _ := by simp only [norm_mul]; ring
        linarith
      have hp_bd : ‖(T f_m).p‖ ≤ 2 * δ * (T f_m).frobNorm := by
        have hlhs : actLeg1 (T f_m).toMat selfFourHalf 0 1 0 0 -
            actLeg2 (T f_m).toMat selfFourHalf 0 1 0 0 = (2 : ℂ) * (T f_m).p := by
          unfold actLeg1 actLeg2 Traceless2C.toMat selfFourHalf mat2C
          simp only [Fin.sum_univ_two, Fin.isValue, mul_one, mul_zero, add_zero, zero_add]
          ring
        have hb := hE_entry_le 0 1 0 0
        rw [← hcomp_diff 0 1 0 0, hlhs, norm_mul] at hb
        have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [hn2] at hb
        linarith
      have hc_bd : ‖(T f_m).c‖ ≤ 4 * δ * (T f_m).frobNorm := by
        have hlhs : actLeg1 (T f_m).toMat selfFourHalf 1 0 1 0 -
            actLeg2 (T f_m).toMat selfFourHalf 1 0 1 0 = (T f_m).c := by
          unfold actLeg1 actLeg2 Traceless2C.toMat selfFourHalf mat2C
          simp only [Fin.sum_univ_two, Fin.isValue, mul_one, mul_zero, add_zero, sub_zero]
        have hb := hE_entry_le 1 0 1 0
        rw [← hcomp_diff 1 0 1 0, hlhs] at hb
        exact hb
      exact ⟨hp_bd, hc_bd⟩
    let Msq : ℕ → ℝ := fun k =>
      ∑ j : Fin (m + 1), if k ≤ j.1 then (T j).frobSq else 0
    let M : ℕ → ℝ := fun k => Real.sqrt (Msq k)
    have hMsq_nn : ∀ k, 0 ≤ Msq k := fun k =>
      Finset.sum_nonneg (fun j _ => by
        by_cases hk : k ≤ j.1
        · have hi : (if k ≤ j.1 then (T j).frobSq else 0) = (T j).frobSq := by simp [hk]
          rw [hi]; exact Traceless2C.frobSq_nonneg _
        · have hi : (if k ≤ j.1 then (T j).frobSq else 0) = 0 := by simp [hk]
          rw [hi])
    have hM_nn : ∀ k, 0 ≤ M k := fun k => Real.sqrt_nonneg _
    have hMsq_mono : ∀ {a b : ℕ}, a ≤ b → Msq b ≤ Msq a := fun {a b} hab => by
      unfold Msq
      apply Finset.sum_le_sum
      intro j _
      by_cases hb : b ≤ j.1
      · have ha : a ≤ j.1 := hab.trans hb
        have hia : (if a ≤ j.1 then (T j).frobSq else 0) = (T j).frobSq := by simp [ha]
        have hib : (if b ≤ j.1 then (T j).frobSq else 0) = (T j).frobSq := by simp [hb]
        rw [hia, hib]
      · have hib : (if b ≤ j.1 then (T j).frobSq else 0) = 0 := by simp [hb]
        rw [hib]
        by_cases ha : a ≤ j.1
        · have hia : (if a ≤ j.1 then (T j).frobSq else 0) = (T j).frobSq := by simp [ha]
          rw [hia]; exact Traceless2C.frobSq_nonneg _
        · have hia : (if a ≤ j.1 then (T j).frobSq else 0) = 0 := by simp [ha]
          rw [hia]
    have hM_mono : ∀ {a b : ℕ}, a ≤ b → M b ≤ M a := fun hab =>
      Real.sqrt_le_sqrt (hMsq_mono hab)
    have hfrob_le_M : ∀ (k : ℕ) (j : Fin (m + 1)), k ≤ j.1 → (T j).frobNorm ≤ M k := by
      intro k j hkj
      unfold Traceless2C.frobNorm M
      apply Real.sqrt_le_sqrt
      unfold Msq
      have hterm := Finset.single_le_sum (f := fun l : Fin (m + 1) =>
        if k ≤ l.1 then (T l).frobSq else 0) (fun l _ => by
        by_cases hl : k ≤ l.1
        · have hi : (if k ≤ l.1 then (T l).frobSq else 0) = (T l).frobSq := by simp [hl]
          rw [hi]; exact Traceless2C.frobSq_nonneg _
        · have hi : (if k ≤ l.1 then (T l).frobSq else 0) = 0 := by simp [hl]
          rw [hi]) (Finset.mem_univ j)
      have hij : (if k ≤ j.1 then (T j).frobSq else 0) = (T j).frobSq := by simp [hkj]
      rwa [hij] at hterm
    have hedge_bds : ∀ (j : Fin m),
        ‖(T ⟨j.1 + 1, by omega⟩).b‖ ≤ 2 * δ * M j.1 ∧
        ‖(T ⟨j.1, by omega⟩).c‖ ≤ 2 * δ * M j.1 ∧
        ‖(T ⟨j.1, by omega⟩).p + starRingEnd ℂ (T ⟨j.1 + 1, by omega⟩).p‖ ≤ 2 * δ * M j.1 := by
      intro j
      have hb2 := hker.1 j trivial trivial
      have hpv : (Y.b2 j).fPos = ⟨j.1, by omega⟩ := by
        rw [(hY2 j).1]; rfl
      have hnv : (Y.b2 j).fNeg = ⟨j.1 + 1, by omega⟩ := by
        rw [(hY2 j).2]; rfl
      rw [hpv, hnv] at hb2
      let E2 : Fin 2 → Fin 2 → ℂ := fun a b => (Y.b2 j).val a b - cafEdgeMat a b
      have hdiff : (fun a b => cMatMul (T ⟨j.1, by omega⟩).toMat cafEdgeMat a b -
          cMatMul cafEdgeMat (adjoint2C (T ⟨j.1 + 1, by omega⟩).toMat) a b) =
          (fun a b => cMatMul E2 (adjoint2C (T ⟨j.1 + 1, by omega⟩).toMat) a b -
            cMatMul (T ⟨j.1, by omega⟩).toMat E2 a b) := by
        funext a b
        have heq := congrFun (congrFun hb2 a) b
        unfold E2
        unfold cMatMul at heq ⊢
        simp only [Fin.sum_univ_two, Fin.isValue] at heq ⊢
        linear_combination heq
      have hfrob_diff : frobNorm2C (fun a b => cMatMul (T ⟨j.1, by omega⟩).toMat cafEdgeMat a b -
          cMatMul cafEdgeMat (adjoint2C (T ⟨j.1 + 1, by omega⟩).toMat) a b) ≤ 2 * δ * M j.1 := by
        rw [hdiff]
        have h1 : frobNorm2C (cMatMul E2 (adjoint2C (T ⟨j.1 + 1, by omega⟩).toMat)) ≤
            frobNorm2C E2 * (T ⟨j.1 + 1, by omega⟩).frobNorm := by
          have := frobNorm2C_cMatMul_le E2 (adjoint2C (T ⟨j.1 + 1, by omega⟩).toMat)
          have hadj : frobNorm2C (adjoint2C (T ⟨j.1 + 1, by omega⟩).toMat) =
              (T ⟨j.1 + 1, by omega⟩).frobNorm := by
            unfold frobNorm2C Traceless2C.frobNorm
            rw [frobSq2C_adjoint2C, (T ⟨j.1 + 1, by omega⟩).frobSq_eq_frobSq2C]
          rwa [hadj] at this
        have h2 : frobNorm2C (cMatMul (T ⟨j.1, by omega⟩).toMat E2) ≤
            (T ⟨j.1, by omega⟩).frobNorm * frobNorm2C E2 := by
          have := frobNorm2C_cMatMul_le (T ⟨j.1, by omega⟩).toMat E2
          have htf : frobNorm2C (T ⟨j.1, by omega⟩).toMat = (T ⟨j.1, by omega⟩).frobNorm := by
            unfold frobNorm2C Traceless2C.frobNorm
            rw [(T ⟨j.1, by omega⟩).frobSq_eq_frobSq2C]
          rwa [htf] at this
        have hE2_le : frobNorm2C E2 ≤ δ := hb2_err j
        have ht1_le : (T ⟨j.1 + 1, by omega⟩).frobNorm ≤ M j.1 :=
          hfrob_le_M j.1 ⟨j.1 + 1, by omega⟩ (Nat.le_succ _)
        have ht0_le : (T ⟨j.1, by omega⟩).frobNorm ≤ M j.1 :=
          hfrob_le_M j.1 ⟨j.1, by omega⟩ (le_refl _)
        have hm1 : frobNorm2C E2 * (T ⟨j.1 + 1, by omega⟩).frobNorm ≤ δ * M j.1 :=
          mul_le_mul hE2_le ht1_le (Real.sqrt_nonneg _) hδ0.le
        have hm2 : (T ⟨j.1, by omega⟩).frobNorm * frobNorm2C E2 ≤ M j.1 * δ :=
          mul_le_mul ht0_le hE2_le (Real.sqrt_nonneg _) (hM_nn _)
        have htri : frobNorm2C (fun a b =>
            cMatMul E2 (adjoint2C (T ⟨j.1 + 1, by omega⟩).toMat) a b -
              cMatMul (T ⟨j.1, by omega⟩).toMat E2 a b) ≤
            frobNorm2C (cMatMul E2 (adjoint2C (T ⟨j.1 + 1, by omega⟩).toMat)) +
              frobNorm2C (cMatMul (T ⟨j.1, by omega⟩).toMat E2) := by
          have hadd := frobNorm2C_add_le
            (cMatMul E2 (adjoint2C (T ⟨j.1 + 1, by omega⟩).toMat))
            (fun a b => -cMatMul (T ⟨j.1, by omega⟩).toMat E2 a b)
          have hneg : frobNorm2C (fun a b => -cMatMul (T ⟨j.1, by omega⟩).toMat E2 a b) =
              frobNorm2C (cMatMul (T ⟨j.1, by omega⟩).toMat E2) := by
            unfold frobNorm2C frobSq2C
            simp only [Complex.normSq_neg]
          rw [hneg] at hadd
          convert hadd using 2
        linarith
      have hentry : ∀ a b, ‖cMatMul (T ⟨j.1, by omega⟩).toMat cafEdgeMat a b -
          cMatMul cafEdgeMat (adjoint2C (T ⟨j.1 + 1, by omega⟩).toMat) a b‖ ≤ 2 * δ * M j.1 :=
        fun a b => (norm_entry_le_frobNorm2C _ a b).trans hfrob_diff
      have hb_bd : ‖(T ⟨j.1 + 1, by omega⟩).b‖ ≤ 2 * δ * M j.1 := by
        have h00 := hentry 0 0
        unfold cMatMul cafEdgeMat adjoint2C Traceless2C.toMat mat2C at h00
        simp only [Fin.sum_univ_two, Fin.isValue, mul_zero, zero_mul, one_mul, add_zero, zero_add,
          zero_sub] at h00
        rwa [norm_neg, Complex.norm_conj] at h00
      have hc_bd : ‖(T ⟨j.1, by omega⟩).c‖ ≤ 2 * δ * M j.1 := by
        have h11 := hentry 1 1
        unfold cMatMul cafEdgeMat adjoint2C Traceless2C.toMat mat2C at h11
        simp only [Fin.sum_univ_two, Fin.isValue, mul_zero, zero_mul, mul_one, add_zero,
          sub_zero] at h11
        exact h11
      have hp_bd : ‖(T ⟨j.1, by omega⟩).p + starRingEnd ℂ (T ⟨j.1 + 1, by omega⟩).p‖ ≤
          2 * δ * M j.1 := by
        have h01 := hentry 0 1
        unfold cMatMul cafEdgeMat adjoint2C Traceless2C.toMat mat2C at h01
        simp only [Fin.sum_univ_two, Fin.isValue, mul_zero, zero_mul, mul_one, one_mul, add_zero,
          zero_add, map_neg] at h01
        have heq : (T ⟨j.1, by omega⟩).p - -starRingEnd ℂ (T ⟨j.1 + 1, by omega⟩).p =
            (T ⟨j.1, by omega⟩).p + starRingEnd ℂ (T ⟨j.1 + 1, by omega⟩).p := by ring
        rwa [heq] at h01
      exact ⟨hb_bd, hc_bd, hp_bd⟩
    have hstep_sq : ∀ k : ℕ, k < m → Msq (k + 1) ≤ C_step ^ 2 * δ ^ 2 * Msq k := by
      intro k hk
      have hp_back : ∀ d : ℕ, d ≤ m → k ≤ m - d →
          ‖(T ⟨m - d, by omega⟩).p‖ ≤ (2 * (d : ℝ) + 2) * δ * M k := by
        intro d
        induction d with
        | zero =>
          intro _ _
          have hm_idx : (⟨m - 0, by omega⟩ : Fin (m + 1)) = f_m := Fin.ext (by simp [f_m])
          rw [hm_idx]
          have h1 : ‖(T f_m).p‖ ≤ 2 * δ * (T f_m).frobNorm := hm_self_bound.1
          have h2 : (T f_m).frobNorm ≤ M k := hfrob_le_M k f_m hk.le
          have h3 : 2 * δ * (T f_m).frobNorm ≤ 2 * δ * M k :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          have h4 : (2 * ((0 : ℕ) : ℝ) + 2) * δ * M k = 2 * δ * M k := by norm_num
          linarith
        | succ d ih =>
          intro hd hkd
          have hd_le : d ≤ m := Nat.le_of_succ_le hd
          have hkd_prev : k ≤ m - d := by omega
          have hih := ih hd_le hkd_prev
          let idx : Fin m := ⟨m - (d + 1), by omega⟩
          have he := (hedge_bds idx).2.2
          have hmono : M idx.1 ≤ M k := hM_mono (by simp [idx]; omega)
          have hed : ‖(T ⟨m - (d + 1), by omega⟩).p + starRingEnd ℂ (T ⟨m - d, by omega⟩).p‖ ≤
              2 * δ * M k := by
            have hidx_eq1 : (⟨idx.1, by omega⟩ : Fin (m + 1)) = ⟨m - (d + 1), by omega⟩ := rfl
            have hidx_eq2 : (⟨idx.1 + 1, Nat.succ_lt_succ idx.isLt⟩ : Fin (m + 1)) =
                ⟨m - d, by omega⟩ :=
              Fin.ext (by simp [idx]; omega)
            rw [hidx_eq1, hidx_eq2] at he
            have h2dm : 2 * δ * M idx.1 ≤ 2 * δ * M k :=
              mul_le_mul_of_nonneg_left hmono (by positivity)
            exact he.trans h2dm
          have htri : ‖(T ⟨m - (d + 1), by omega⟩).p‖ ≤
              ‖(T ⟨m - (d + 1), by omega⟩).p + starRingEnd ℂ (T ⟨m - d, by omega⟩).p‖ +
              ‖starRingEnd ℂ (T ⟨m - d, by omega⟩).p‖ := by
            calc
              _ = ‖((T ⟨m - (d + 1), by omega⟩).p + starRingEnd ℂ (T ⟨m - d, by omega⟩).p) -
                  starRingEnd ℂ (T ⟨m - d, by omega⟩).p‖ := by ring_nf
              _ ≤ _ := norm_sub_le _ _
          rw [Complex.norm_conj] at htri
          have hcast : (2 * ((d + 1 : ℕ) : ℝ) + 2) * δ * M k =
              2 * δ * M k + (2 * (d : ℝ) + 2) * δ * M k := by
            push_cast; ring
          linarith
      have hterm_bd : ∀ j : Fin (m + 1), k + 1 ≤ j.1 →
          (T j).frobSq ≤ (2 * C_p ^ 2 + 20) * δ ^ 2 * Msq k := by
        intro j hkj
        have hjp : ‖(T j).p‖ ≤ C_p * δ * M k := by
          have hd_le : m - j.1 ≤ m := Nat.sub_le m j.1
          have hkd : k ≤ m - (m - j.1) := by omega
          have hpb := hp_back (m - j.1) hd_le hkd
          have hj_eq : (⟨m - (m - j.1), by omega⟩ : Fin (m + 1)) = j :=
            Fin.ext (by simp; omega)
          rw [hj_eq] at hpb
          have hdm : ((m - j.1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m j.1)
          have hle_cp : 2 * ((m - j.1 : ℕ) : ℝ) + 2 ≤ C_p := by unfold C_p; linarith
          have hm1 : (2 * ((m - j.1 : ℕ) : ℝ) + 2) * δ * M k ≤ C_p * δ * M k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_cp hδ0.le) (hM_nn _)
          exact hpb.trans hm1
        have hjb : ‖(T j).b‖ ≤ 2 * δ * M k := by
          let idx : Fin m := ⟨j.1 - 1, by omega⟩
          have he := (hedge_bds idx).1
          have hj_eq : (⟨idx.1 + 1, by omega⟩ : Fin (m + 1)) = j :=
            Fin.ext (by simp [idx]; omega)
          rw [hj_eq] at he
          have hmono : M idx.1 ≤ M k := hM_mono (by simp [idx]; omega)
          have h2dm : 2 * δ * M idx.1 ≤ 2 * δ * M k :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
          exact he.trans h2dm
        have hjc : ‖(T j).c‖ ≤ 4 * δ * M k := by
          by_cases hjm : j.1 < m
          · let idx : Fin m := ⟨j.1, hjm⟩
            have he := (hedge_bds idx).2.1
            have hmono : M idx.1 ≤ M k := hM_mono (by simp [idx]; omega)
            have h2dm : 2 * δ * M idx.1 ≤ 2 * δ * M k :=
              mul_le_mul_of_nonneg_left hmono (by positivity)
            have h4dm : 2 * δ * M k ≤ 4 * δ * M k := by
              have hdm_nn : 0 ≤ δ * M k := mul_nonneg hδ0.le (hM_nn _)
              linarith
            have hidx_eq : (⟨idx.1, by omega⟩ : Fin (m + 1)) = j := Fin.ext rfl
            rw [hidx_eq] at he
            exact he.trans (h2dm.trans h4dm)
          · have hjm_eq : j = f_m := Fin.ext (by simp [f_m]; omega)
            rw [hjm_eq]
            have h1 : ‖(T f_m).c‖ ≤ 4 * δ * (T f_m).frobNorm := hm_self_bound.2
            have h2 : (T f_m).frobNorm ≤ M k := hfrob_le_M k f_m (by omega)
            have h3 : 4 * δ * (T f_m).frobNorm ≤ 4 * δ * M k :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
            exact h1.trans h3
        have hp2 : Complex.normSq (T j).p ≤ C_p ^ 2 * δ ^ 2 * Msq k := by
          rw [Complex.normSq_eq_norm_sq]
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hjp 2
          calc
            ‖(T j).p‖ ^ 2 ≤ (C_p * δ * M k) ^ 2 := hsq
            _ = C_p ^ 2 * δ ^ 2 * (M k) ^ 2 := by ring
            _ = C_p ^ 2 * δ ^ 2 * Msq k := by
              unfold M; rw [Real.sq_sqrt (hMsq_nn k)]
        have hb2 : Complex.normSq (T j).b ≤ 4 * δ ^ 2 * Msq k := by
          rw [Complex.normSq_eq_norm_sq]
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hjb 2
          calc
            ‖(T j).b‖ ^ 2 ≤ (2 * δ * M k) ^ 2 := hsq
            _ = 4 * δ ^ 2 * (M k) ^ 2 := by ring
            _ = 4 * δ ^ 2 * Msq k := by
              unfold M; rw [Real.sq_sqrt (hMsq_nn k)]
        have hc2 : Complex.normSq (T j).c ≤ 16 * δ ^ 2 * Msq k := by
          rw [Complex.normSq_eq_norm_sq]
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hjc 2
          calc
            ‖(T j).c‖ ^ 2 ≤ (4 * δ * M k) ^ 2 := hsq
            _ = 16 * δ ^ 2 * (M k) ^ 2 := by ring
            _ = 16 * δ ^ 2 * Msq k := by
              unfold M; rw [Real.sq_sqrt (hMsq_nn k)]
        unfold Traceless2C.frobSq
        linarith
      have hsum_le : Msq (k + 1) ≤
          ∑ _j : Fin (m + 1), (2 * C_p ^ 2 + 20) * δ ^ 2 * Msq k := by
        unfold Msq
        apply Finset.sum_le_sum
        intro j _
        by_cases hkj : k + 1 ≤ j.1
        · have hi : (if k + 1 ≤ j.1 then (T j).frobSq else 0) = (T j).frobSq := by simp [hkj]
          rw [hi]; exact hterm_bd j hkj
        · have hi : (if k + 1 ≤ j.1 then (T j).frobSq else 0) = 0 := by simp [hkj]
          rw [hi]
          exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg δ)) (hMsq_nn k)
      have hcs_sq : C_step ^ 2 = ((m : ℝ) + 1) * (2 * C_p ^ 2 + 20) := by
        unfold C_step
        rw [Real.sq_sqrt (by positivity)]
      calc
        Msq (k + 1) ≤ ∑ _j : Fin (m + 1), (2 * C_p ^ 2 + 20) * δ ^ 2 * Msq k := hsum_le
        _ = ((m : ℝ) + 1) * ((2 * C_p ^ 2 + 20) * δ ^ 2 * Msq k) := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; ring
        _ = C_step ^ 2 * δ ^ 2 * Msq k := by rw [hcs_sq]; ring
    have hstep_sqrt : ∀ k : ℕ, k < m → M (k + 1) ≤ C_step * δ * M k := by
      intro k hk
      unfold M
      have hrt := Real.sqrt_le_sqrt (hstep_sq k hk)
      have hsq_eq : Real.sqrt (C_step ^ 2 * δ ^ 2 * Msq k) = C_step * δ * Real.sqrt (Msq k) := by
        rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hCs_pos.le, Real.sqrt_sq hδ0.le]
      rwa [hsq_eq] at hrt
    have hchain : ∀ k : ℕ, k ≤ m → M k ≤ (C_step * δ) ^ k * M 0 := by
      intro k
      induction k with
      | zero => intro _; norm_num
      | succ k ih =>
        intro hk
        have h1 : M (k + 1) ≤ C_step * δ * M k := hstep_sqrt k hk
        have h2 : M k ≤ (C_step * δ) ^ k * M 0 := ih (Nat.le_of_succ_le hk)
        have h3 : C_step * δ * M k ≤ C_step * δ * ((C_step * δ) ^ k * M 0) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hCs_pos.le hδ0.le)
        calc
          M (k + 1) ≤ C_step * δ * ((C_step * δ) ^ k * M 0) := h1.trans h3
          _ = (C_step * δ) ^ (k + 1) * M 0 := by rw [pow_succ']; ring
    have hm_low : 1 ≤ 8 * δ * (T f_m).frobSq := by
      have hq1 : (T f_m).q = 1 := hq f_m trivial
      have hq_norm : (1 : ℝ) = ‖(T f_m).p ^ 2 + (T f_m).b * (T f_m).c‖ := by
        have h1 := congrArg norm hq1
        unfold Traceless2C.q at h1
        simpa using h1.symm
      have hb_le : ‖(T f_m).b‖ ≤ (T f_m).frobNorm := by
        unfold Traceless2C.frobNorm
        rw [(T f_m).frobSq_eq_frobSq2C]
        exact norm_entry_le_frobNorm2C (T f_m).toMat 0 1
      have htri : (1 : ℝ) ≤ ‖(T f_m).p‖ ^ 2 + ‖(T f_m).b‖ * ‖(T f_m).c‖ := by
        calc
          (1 : ℝ) = ‖(T f_m).p ^ 2 + (T f_m).b * (T f_m).c‖ := hq_norm
          _ ≤ ‖(T f_m).p ^ 2‖ + ‖(T f_m).b * (T f_m).c‖ := norm_add_le _ _
          _ = ‖(T f_m).p‖ ^ 2 + ‖(T f_m).b‖ * ‖(T f_m).c‖ := by rw [norm_pow, norm_mul]
      have hp2 : ‖(T f_m).p‖ ^ 2 ≤ 4 * δ ^ 2 * (T f_m).frobSq := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hm_self_bound.1 2
        calc
          ‖(T f_m).p‖ ^ 2 ≤ (2 * δ * (T f_m).frobNorm) ^ 2 := h1
          _ = 4 * δ ^ 2 * (T f_m).frobNorm ^ 2 := by ring
          _ = 4 * δ ^ 2 * (T f_m).frobSq := by
            unfold Traceless2C.frobNorm; rw [Real.sq_sqrt (Traceless2C.frobSq_nonneg _)]
      have hbc : ‖(T f_m).b‖ * ‖(T f_m).c‖ ≤ 4 * δ * (T f_m).frobSq := by
        have h1 := mul_le_mul hb_le hm_self_bound.2 (norm_nonneg _) (Real.sqrt_nonneg _)
        calc
          ‖(T f_m).b‖ * ‖(T f_m).c‖ ≤ (T f_m).frobNorm * (4 * δ * (T f_m).frobNorm) := h1
          _ = 4 * δ * (T f_m).frobNorm ^ 2 := by ring
          _ = 4 * δ * (T f_m).frobSq := by
            unfold Traceless2C.frobNorm; rw [Real.sq_sqrt (Traceless2C.frobSq_nonneg _)]
      have hδ_sq : δ ^ 2 ≤ δ := by nlinarith
      have h4_le : 4 * δ ^ 2 * (T f_m).frobSq ≤ 4 * δ * (T f_m).frobSq :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_sq (by norm_num))
          (Traceless2C.frobSq_nonneg _)
      linarith
    have hMsq_m : Msq m = (T f_m).frobSq := by
      unfold Msq
      have hsingle : ∀ j : Fin (m + 1), (if m ≤ j.1 then (T j).frobSq else 0) =
          if j = f_m then (T f_m).frobSq else 0 := fun j => by
        by_cases hj : j = f_m
        · subst hj; simp [f_m]
        · have hm_lt : ¬ (m ≤ j.1) := by
            intro hle; apply hj; exact Fin.ext (by simp [f_m]; omega)
          have h1 : (if m ≤ j.1 then (T j).frobSq else 0) = 0 := by simp [hm_lt]
          have h2 : (if j = f_m then (T f_m).frobSq else 0) = 0 := by simp [hj]
          rw [h1, h2]
      rw [Finset.sum_congr rfl (fun j _ => hsingle j), Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
    have hMm_low : (1 / Real.sqrt 8) * δ ^ (-(1 / 2 : ℝ)) ≤ M m := by
      have hrt : (1 / Real.sqrt 8) * δ ^ (-(1 / 2 : ℝ)) = Real.sqrt (1 / (8 * δ)) := by
        have hsqrt_inv : Real.sqrt (δ⁻¹) = δ ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul hδ0.le]
          ring_nf
        have h18 : (1 / Real.sqrt 8) = Real.sqrt (1 / 8) := by
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
        calc
          (1 / Real.sqrt 8) * δ ^ (-(1 / 2 : ℝ)) = (1 / Real.sqrt 8) * Real.sqrt (δ⁻¹) := by
            rw [hsqrt_inv]
          _ = Real.sqrt (1 / 8) * Real.sqrt (δ⁻¹) := by rw [h18]
          _ = Real.sqrt ((1 / 8) * δ⁻¹) :=
            (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 8) (δ⁻¹)).symm
          _ = Real.sqrt (1 / (8 * δ)) := by ring_nf
      rw [hrt]
      unfold M
      rw [hMsq_m]
      apply Real.sqrt_le_sqrt
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hM0_eq : M 0 = Real.sqrt (∑ k : Fin (m + 1), (T k).frobSq) := by
      unfold M Msq
      have hsum : (∑ j : Fin (m + 1), if 0 ≤ j.1 then (T j).frobSq else 0) =
          ∑ k : Fin (m + 1), (T k).frobSq := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have h0 : (0 : ℕ) ≤ j.1 := Nat.zero_le j.1
        simp only [h0, ite_true]
      rw [hsum]
    have hMm_chain := hchain m (le_refl m)
    have hpow_mul : (C_step * δ) ^ m * M 0 = C_step ^ m * δ ^ (m : ℝ) * M 0 := by
      rw [mul_pow, Real.rpow_natCast]
    have hfin : (1 / Real.sqrt 8) * δ ^ (-(1 / 2 : ℝ)) ≤ C_step ^ m * δ ^ (m : ℝ) * M 0 := by
      linarith [hMm_low, hMm_chain, hpow_mul]
    have hdiv : ((1 / Real.sqrt 8) / C_step ^ m) * δ ^ (-((m : ℝ) + 1 / 2)) ≤ M 0 := by
      have hCpow_pos : 0 < C_step ^ m := pow_pos hCs_pos m
      have hδpow_pos : 0 < δ ^ (m : ℝ) := Real.rpow_pos_of_pos hδ0 _
      have hexp : δ ^ (-((m : ℝ) + 1 / 2)) = δ ^ (-(1 / 2 : ℝ)) / δ ^ (m : ℝ) := by
        rw [div_eq_mul_inv (δ ^ (-(1 / 2 : ℝ))) (δ ^ (m : ℝ)),
          ← Real.rpow_neg hδ0.le (m : ℝ), ← Real.rpow_add hδ0]
        ring_nf
      rw [hexp]
      calc
        ((1 / Real.sqrt 8) / C_step ^ m) * (δ ^ (-(1 / 2 : ℝ)) / δ ^ (m : ℝ))
            = ((1 / Real.sqrt 8) * δ ^ (-(1 / 2 : ℝ))) / (C_step ^ m * δ ^ (m : ℝ)) := by ring
        _ ≤ (C_step ^ m * δ ^ (m : ℝ) * M 0) / (C_step ^ m * δ ^ (m : ℝ)) :=
          div_le_div_of_nonneg_right hfin (mul_nonneg hCpow_pos.le hδpow_pos.le)
        _ = M 0 := by field_simp [hCpow_pos.ne', hδpow_pos.ne']
    rwa [← hM0_eq]

/-- **Claim I15 (Sharp Integer Exponent Family)**: For every integer chain length `m ≥ 1`, the
explicit system `sharpIntFamily m hm` has kernel on `{m}` consisting solely of real diagonal
`diag(t, -t)` (`b = 0`, `c = 0`, `p.im = 0`), exhibits exact smooth `O(h)` realizable paths
requiring `‖T₀‖_F² ≤ 6 * h^{-2m}`, and enforces the sharp lower bound `c_low * δ^{-m} ≤ ‖T‖_F`
across every `δ`-close realizable perturbation (`[Full General]`). -/
theorem i15_sharp_integer_family (m : ℕ) (hm : 1 ≤ m) :
    (∀ T : Fin (m + 1) → Traceless2C,
      InKerA (fun f => f = ⟨m, Nat.lt_succ_self m⟩) (sharpIntFamily m hm) T →
      (T ⟨m, Nat.lt_succ_self m⟩).b = 0 ∧ (T ⟨m, Nat.lt_succ_self m⟩).c = 0 ∧
      ((T ⟨m, Nat.lt_succ_self m⟩).p).im = 0) ∧
    (∀ h : ℝ, 0 < h → h ≤ 1 →
      let Tfn : Fin (m + 1) → Traceless2C := fun k =>
        if hk : k.1 < m then
          ⟨(((-1 : ℝ) ^ (m - 1 - k.1) : ℝ) : ℂ),
           ((-2 / h ^ (m - k.1) : ℝ) : ℂ), 0⟩
        else ⟨1, 0, 0⟩
      let Yh : WhitenedList (m + 1) m 1 :=
        { b2 := fun k => ⟨((sharpIntFamily m hm).b2 k).fPos, ((sharpIntFamily m hm).b2 k).fNeg,
            if k.1 + 1 = m then mat2C 1 1 0 (h : ℂ) else mat2C 0 1 (h : ℂ) 0⟩
          b4 := fun k => (sharpIntFamily m hm).b4 k }
      (∀ k : Fin (m + 1), (Tfn k).q = 1) ∧
      InKerA (fun _ => True) Yh Tfn ∧
      stackNorm (subList Yh (sharpIntFamily m hm)) ≤ Real.sqrt (m : ℝ) * h ∧
      (Tfn ⟨0, Nat.zero_lt_succ m⟩).frobSq ≤ 6 * h ^ (-(2 * (m : ℝ)))) ∧
    (∃ c_low : ℝ, 0 < c_low ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ (Y : WhitenedList (m + 1) m 1) (T : Fin (m + 1) → Traceless2C),
        (∀ k, (Y.b2 k).fPos = ((sharpIntFamily m hm).b2 k).fPos ∧
          (Y.b2 k).fNeg = ((sharpIntFamily m hm).b2 k).fNeg) →
        (∀ k, (Y.b4 k).f₁ = ((sharpIntFamily m hm).b4 k).f₁ ∧
          (Y.b4 k).f₂ = ((sharpIntFamily m hm).b4 k).f₂ ∧
          (Y.b4 k).g₁ = ((sharpIntFamily m hm).b4 k).g₁ ∧
          (Y.b4 k).g₂ = ((sharpIntFamily m hm).b4 k).g₂) →
        stackNorm (subList Y (sharpIntFamily m hm)) ≤ δ →
        IsCompatibleS (fun _ => True) Y T →
        c_low * δ ^ (-(m : ℝ)) ≤ Real.sqrt (∑ k : Fin (m + 1), (T k).frobSq)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T hker
    let f_m : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have hm01 := hker.2 0 0 1 (by decide) rfl rfl
    have hm02 := hker.2 0 0 2 (by decide) rfl rfl
    have hb_eq := congrFun (congrFun (congrFun (congrFun hm01 0) 1) 1) 1
    have hc_eq := congrFun (congrFun (congrFun (congrFun hm01 1) 0) 0) 0
    have hp_eq := congrFun (congrFun (congrFun (congrFun hm02 0) 0) 0) 0
    unfold actBlock4Slot actLeg1 actLeg2 actLeg3Conj Traceless2C.toMat sharpIntFamily
      selfFourInt Block4.slotVertex mat2C at hb_eq hc_eq hp_eq
    simp only [Fin.sum_univ_two, Fin.isValue, mul_one, mul_zero, add_zero, zero_add]
      at hb_eq hc_eq hp_eq
    have hb0 : (T f_m).b = 0 := hb_eq
    have hc0 : (T f_m).c = 0 := hc_eq
    have him : ((T f_m).p).im = 0 := by
      have him_eq := congrArg Complex.im hp_eq
      rw [Complex.conj_im] at him_eq
      linarith
    exact ⟨hb0, hc0, him⟩
  · intro h hh0 hh1 Tfn Yh
    have hq_ok : ∀ k : Fin (m + 1), (Tfn k).q = 1 := fun k => by
      unfold Tfn Traceless2C.q
      by_cases hk : k.1 < m
      · have hd : (if hk' : k.1 < m then
            ({ p := (((-1 : ℝ) ^ (m - 1 - k.1) : ℝ) : ℂ),
               b := ((-2 / h ^ (m - k.1) : ℝ) : ℂ), c := 0 } : Traceless2C)
            else ⟨1, 0, 0⟩) =
            ⟨(((-1 : ℝ) ^ (m - 1 - k.1) : ℝ) : ℂ), ((-2 / h ^ (m - k.1) : ℝ) : ℂ), 0⟩ := by
          simp [hk]
        rw [hd]
        simp only [mul_zero, add_zero]
        rw [← Complex.ofReal_pow, ← pow_mul, mul_comm (m - 1 - k.1) 2, pow_mul]
        have hsq : (-1 : ℝ) ^ 2 = 1 := by norm_num
        rw [hsq, one_pow, Complex.ofReal_one]
      · have hd : (if hk' : k.1 < m then
            ({ p := (((-1 : ℝ) ^ (m - 1 - k.1) : ℝ) : ℂ),
               b := ((-2 / h ^ (m - k.1) : ℝ) : ℂ), c := 0 } : Traceless2C)
            else ⟨1, 0, 0⟩) = ⟨1, 0, 0⟩ := by
          simp [hk]
        rw [hd]; norm_num
    have hker_ok : InKerA (fun _ => True) Yh Tfn := by
      refine ⟨fun k _ _ => ?_, fun k j₁ j₂ _ _ _ => ?_⟩
      · have hne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0.ne'
        rw [mat2C_eq_iff]
        by_cases hlast : k.1 + 1 = m
        · have hk_lt : k.1 < m := by omega
          have h1 : (Tfn ((Yh.b2 k).fPos)).toMat =
              mat2C (((-1 : ℝ) ^ (m - 1 - k.1) : ℝ) : ℂ) ((-2 / h ^ (m - k.1) : ℝ) : ℂ) 0
                (-(((-1 : ℝ) ^ (m - 1 - k.1) : ℝ) : ℂ)) := by
            have hf : (Yh.b2 k).fPos = ⟨k.1, by omega⟩ := rfl
            rw [hf]
            have hd : Tfn ⟨k.1, by omega⟩ =
                ⟨(((-1 : ℝ) ^ (m - 1 - k.1) : ℝ) : ℂ),
                  ((-2 / h ^ (m - k.1) : ℝ) : ℂ), 0⟩ := by
              unfold Tfn; simp [hk_lt]
            rw [hd]; rfl
          have h2 : adjoint2C (Tfn ((Yh.b2 k).fNeg)).toMat = mat2C 1 0 0 (-1) := by
            have hf : (Yh.b2 k).fNeg = ⟨k.1 + 1, by omega⟩ := rfl
            have hnot : ¬ (k.1 + 1 < m) := by omega
            rw [hf]
            have hd : Tfn ⟨k.1 + 1, by omega⟩ = ⟨1, 0, 0⟩ := by
              unfold Tfn; simp [hnot]
            rw [hd]
            rw [mat2C_eq_iff]
            unfold adjoint2C Traceless2C.toMat mat2C
            dsimp only
            simp only [map_one, map_zero, map_neg]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial
          have hval : (Yh.b2 k).val = mat2C 1 1 0 (h : ℂ) := by
            unfold Yh; simp only [hlast, ite_true]
          have hpow1 : m - 1 - k.1 = 0 := by omega
          have hpow2 : m - k.1 = 1 := by omega
          rw [h1, h2, hval]
          unfold cMatMul mat2C
          simp only [Fin.sum_univ_two, Fin.isValue, hpow1, hpow2, pow_zero, pow_one,
            Complex.ofReal_one]
          refine ⟨?_, ?_, ?_, ?_⟩
          · ring
          · push_cast; field_simp [hne]; ring
          · ring
          · ring
        · have hk_lt : k.1 < m := by omega
          have hk1_lt : k.1 + 1 < m := by omega
          have h1 : (Tfn ((Yh.b2 k).fPos)).toMat =
              mat2C (((-1 : ℝ) ^ (m - 1 - k.1) : ℝ) : ℂ) ((-2 / h ^ (m - k.1) : ℝ) : ℂ) 0
                (-(((-1 : ℝ) ^ (m - 1 - k.1) : ℝ) : ℂ)) := by
            have hf : (Yh.b2 k).fPos = ⟨k.1, by omega⟩ := rfl
            rw [hf]
            have hd : Tfn ⟨k.1, by omega⟩ =
                ⟨(((-1 : ℝ) ^ (m - 1 - k.1) : ℝ) : ℂ),
                  ((-2 / h ^ (m - k.1) : ℝ) : ℂ), 0⟩ := by
              unfold Tfn; simp [hk_lt]
            rw [hd]; rfl
          have h2 : adjoint2C (Tfn ((Yh.b2 k).fNeg)).toMat =
              mat2C (((-1 : ℝ) ^ (m - 1 - (k.1 + 1)) : ℝ) : ℂ) 0
                ((-2 / h ^ (m - (k.1 + 1)) : ℝ) : ℂ)
                (-(((-1 : ℝ) ^ (m - 1 - (k.1 + 1)) : ℝ) : ℂ)) := by
            have hf : (Yh.b2 k).fNeg = ⟨k.1 + 1, by omega⟩ := rfl
            rw [hf]
            have hd : Tfn ⟨k.1 + 1, by omega⟩ =
                ⟨(((-1 : ℝ) ^ (m - 1 - (k.1 + 1)) : ℝ) : ℂ),
                  ((-2 / h ^ (m - (k.1 + 1)) : ℝ) : ℂ), 0⟩ := by
              unfold Tfn; simp [hk1_lt]
            rw [hd]
            rw [mat2C_eq_iff]
            unfold adjoint2C Traceless2C.toMat mat2C
            dsimp only
            simp only [Complex.conj_ofReal, map_zero, map_neg]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial
          have hval : (Yh.b2 k).val = mat2C 0 1 (h : ℂ) 0 := by
            unfold Yh; simp only [hlast, ite_false]
          have hpow_p : m - 1 - k.1 = (m - 1 - (k.1 + 1)) + 1 := by omega
          have hpow_b : m - k.1 = (m - (k.1 + 1)) + 1 := by omega
          rw [h1, h2, hval]
          unfold cMatMul mat2C
          simp only [Fin.sum_univ_two, Fin.isValue, hpow_p, hpow_b, pow_succ]
          refine ⟨?_, ?_, ?_, ?_⟩
          · push_cast; field_simp [hne]; ring
          · push_cast; ring
          · push_cast; ring
          · ring
      · have hk0 : k = 0 := Fin.ext (by omega)
        subst hk0
        let f_m : Fin (m + 1) := ⟨m, by omega⟩
        have htm : (Tfn f_m).toMat = mat2C 1 0 0 (-1) := by
          have hf : ¬ (f_m.1 < m) := by simp [f_m]
          have hd : Tfn f_m = ⟨1, 0, 0⟩ := by unfold Tfn; simp [hf]
          rw [hd]; rfl
        have hact_diag : ∀ j : Fin 4,
            actBlock4Slot j (Tfn ((Yh.b4 0).slotVertex j)).toMat (Yh.b4 0).val =
            fun i₁ i₂ p₁ p₂ => if i₁ = 0 ∧ i₂ = 0 ∧ p₁ = 0 ∧ p₂ = 0 then (1 : ℂ)
              else if i₁ = 1 ∧ i₂ = 1 ∧ p₁ = 1 ∧ p₂ = 1 then (-1 : ℂ) else 0 := by
          intro j
          have hv : (Yh.b4 0).slotVertex j = f_m := by
            unfold Yh sharpIntFamily Block4.slotVertex f_m
            rcases j with ⟨_ | _ | _ | _ | r, hr⟩ <;> first | rfl | omega
          rw [hv, htm]
          have hval : (Yh.b4 0).val = selfFourInt := rfl
          rw [hval]
          funext i₁ i₂ p₁ p₂
          rcases fin4_eq j with rfl | rfl | rfl | rfl
          · unfold actBlock4Slot actLeg1 selfFourInt mat2C
            rcases fin2_eq_zero_or_one i₁ with rfl | rfl <;>
              rcases fin2_eq_zero_or_one i₂ with rfl | rfl <;>
              rcases fin2_eq_zero_or_one p₁ with rfl | rfl <;>
              rcases fin2_eq_zero_or_one p₂ with rfl | rfl <;>
              simp [Fin.sum_univ_two]
          · unfold actBlock4Slot actLeg2 selfFourInt mat2C
            rcases fin2_eq_zero_or_one i₁ with rfl | rfl <;>
              rcases fin2_eq_zero_or_one i₂ with rfl | rfl <;>
              rcases fin2_eq_zero_or_one p₁ with rfl | rfl <;>
              rcases fin2_eq_zero_or_one p₂ with rfl | rfl <;>
              simp [Fin.sum_univ_two]
          · unfold actBlock4Slot actLeg3Conj selfFourInt mat2C
            rcases fin2_eq_zero_or_one i₁ with rfl | rfl <;>
              rcases fin2_eq_zero_or_one i₂ with rfl | rfl <;>
              rcases fin2_eq_zero_or_one p₁ with rfl | rfl <;>
              rcases fin2_eq_zero_or_one p₂ with rfl | rfl <;>
              simp [Fin.sum_univ_two]
          · unfold actBlock4Slot actLeg4Conj selfFourInt mat2C
            rcases fin2_eq_zero_or_one i₁ with rfl | rfl <;>
              rcases fin2_eq_zero_or_one i₂ with rfl | rfl <;>
              rcases fin2_eq_zero_or_one p₁ with rfl | rfl <;>
              rcases fin2_eq_zero_or_one p₂ with rfl | rfl <;>
              simp [Fin.sum_univ_two]
        rw [hact_diag j₁, hact_diag j₂]
    have hnorm_bd : stackNorm (subList Yh (sharpIntFamily m hm)) ≤ Real.sqrt (m : ℝ) * h := by
      unfold stackNorm
      have hrt : Real.sqrt (m : ℝ) * h = Real.sqrt ((m : ℝ) * h ^ 2) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hh0.le]
      rw [hrt]
      apply Real.sqrt_le_sqrt
      unfold stackSqNorm subList
      have hb2_eq : ∑ k : Fin m, frobSq2C (fun i j =>
          (Yh.b2 k).val i j - ((sharpIntFamily m hm).b2 k).val i j) = (m : ℝ) * h ^ 2 := by
        have hterm : ∀ k : Fin m, frobSq2C (fun i j =>
            (Yh.b2 k).val i j - ((sharpIntFamily m hm).b2 k).val i j) = h ^ 2 := fun k => by
          by_cases hlast : k.1 + 1 = m
          · unfold Yh sharpIntFamily cafLastIntMat frobSq2C mat2C
            simp only [hlast, ite_true, sub_self, sub_zero, Complex.normSq_zero,
              Complex.normSq_ofReal, zero_add, add_zero, sq]
          · unfold Yh sharpIntFamily cafEdgeMat frobSq2C mat2C
            simp only [hlast, ite_false, sub_self, sub_zero, Complex.normSq_zero,
              Complex.normSq_ofReal, zero_add, add_zero, sq]
        rw [Finset.sum_congr rfl (fun k _ => hterm k)]
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hb4_eq : ∑ k : Fin 1, frobSq4 (fun i₁ i₂ p₁ p₂ =>
          (Yh.b4 k).val i₁ i₂ p₁ p₂ - ((sharpIntFamily m hm).b4 k).val i₁ i₂ p₁ p₂) = 0 := by
        rw [Fin.sum_univ_one]
        unfold Yh frobSq4
        simp only [sub_self, Complex.normSq_zero, Finset.sum_const_zero]
      rw [hb2_eq, hb4_eq, add_zero]
    have hfrob_bd : (Tfn ⟨0, Nat.zero_lt_succ m⟩).frobSq ≤ 6 * h ^ (-(2 * (m : ℝ))) := by
      have h0_lt : (0 : ℕ) < m := hm
      have hd0 : Tfn ⟨0, Nat.zero_lt_succ m⟩ =
          ⟨(((-1 : ℝ) ^ (m - 1) : ℝ) : ℂ), ((-2 / h ^ m : ℝ) : ℂ), 0⟩ := by
        unfold Tfn; simp [h0_lt]
      rw [hd0]
      unfold Traceless2C.frobSq
      simp only [Complex.normSq_zero, add_zero, Complex.normSq_ofReal]
      have hp_eq : ((-1 : ℝ) ^ (m - 1)) * ((-1 : ℝ) ^ (m - 1)) = 1 := by
        rw [← sq, ← pow_mul, mul_comm (m - 1) 2, pow_mul]; norm_num
      have h1_le : (1 : ℝ) ≤ h ^ (-(2 * (m : ℝ))) := by
        have h1e : (1 : ℝ) = h ^ (0 : ℝ) := (Real.rpow_zero h).symm
        rw [h1e]
        apply Real.rpow_le_rpow_of_exponent_ge hh0 hh1
        linarith
      have hb_eq : (-2 / h ^ m) * (-2 / h ^ m) = 4 * h ^ (-(2 * (m : ℝ))) := by
        have hpow_neg : (h ^ (m : ℝ))⁻¹ = h ^ (-(m : ℝ)) := (Real.rpow_neg hh0.le m).symm
        calc
          (-2 / h ^ m) * (-2 / h ^ m) = 4 * (h ^ (m : ℝ))⁻¹ * (h ^ (m : ℝ))⁻¹ := by
            rw [Real.rpow_natCast]; ring
          _ = 4 * (h ^ (-(m : ℝ)) * h ^ (-(m : ℝ))) := by rw [hpow_neg]; ring
          _ = 4 * h ^ (-(2 * (m : ℝ))) := by rw [← Real.rpow_add hh0]; ring_nf
      rw [hp_eq, hb_eq]
      linarith
    exact ⟨hq_ok, hker_ok, hnorm_bd, hfrob_bd⟩
  · let C_p : ℝ := 2 * (m : ℝ) + 6
    let C_step : ℝ := Real.sqrt (((m : ℝ) + 1) * (2 * C_p ^ 2 + 32))
    have hCs_pos : 0 < C_step := by unfold C_step; exact Real.sqrt_pos.mpr (by positivity)
    let c_low : ℝ := Real.sqrt 2 / C_step ^ m
    refine ⟨c_low, div_pos (Real.sqrt_pos.mpr (by norm_num)) (pow_pos hCs_pos m), ?_⟩
    intro δ hδ0 hδ1 Y T hY2 hY4 hdist ⟨hker, hq⟩
    have hb2_err : ∀ k : Fin m,
        frobNorm2C (fun i j => (Y.b2 k).val i j - ((sharpIntFamily m hm).b2 k).val i j) ≤ δ := by
      intro k
      have hsq : frobSq2C (fun i j =>
          (Y.b2 k).val i j - ((sharpIntFamily m hm).b2 k).val i j) ≤ δ ^ 2 := by
        have hle : frobSq2C (fun i j =>
            (Y.b2 k).val i j - ((sharpIntFamily m hm).b2 k).val i j) ≤
            stackSqNorm (subList Y (sharpIntFamily m hm)) := by
          unfold stackSqNorm subList
          have hs := Finset.single_le_sum (f := fun j : Fin m =>
            frobSq2C (fun i l => (Y.b2 j).val i l - ((sharpIntFamily m hm).b2 j).val i l))
            (fun j _ => frobSq2C_nonneg (fun i l =>
              (Y.b2 j).val i l - ((sharpIntFamily m hm).b2 j).val i l)) (Finset.mem_univ k)
          have h4_nn : 0 ≤ ∑ j : Fin 1, frobSq4 (fun i₁ i₂ p₁ p₂ =>
              (Y.b4 j).val i₁ i₂ p₁ p₂ - ((sharpIntFamily m hm).b4 j).val i₁ i₂ p₁ p₂) :=
            Finset.sum_nonneg (fun _ _ => by
              unfold frobSq4
              exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
                Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
                  Complex.normSq_nonneg _)))))
          linarith
        have hd_sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdist 2
        unfold stackNorm at hd_sq
        rw [Real.sq_sqrt (stackSqNorm_nonneg _)] at hd_sq
        exact hle.trans hd_sq
      unfold frobNorm2C
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hδ0.le] at hrt
    have hb4_err : Real.sqrt (frobSq4 (fun i₁ i₂ p₁ p₂ =>
        (Y.b4 0).val i₁ i₂ p₁ p₂ - selfFourInt i₁ i₂ p₁ p₂)) ≤ δ := by
      have hsq : frobSq4 (fun i₁ i₂ p₁ p₂ =>
          (Y.b4 0).val i₁ i₂ p₁ p₂ - selfFourInt i₁ i₂ p₁ p₂) ≤ δ ^ 2 := by
        have hle : frobSq4 (fun i₁ i₂ p₁ p₂ =>
            (Y.b4 0).val i₁ i₂ p₁ p₂ - selfFourInt i₁ i₂ p₁ p₂) ≤
            stackSqNorm (subList Y (sharpIntFamily m hm)) := by
          unfold stackSqNorm subList
          have h2_nn : 0 ≤ ∑ k : Fin m, frobSq2C (fun i j =>
              (Y.b2 k).val i j - ((sharpIntFamily m hm).b2 k).val i j) :=
            Finset.sum_nonneg (fun _ _ => frobSq2C_nonneg _)
          rw [Fin.sum_univ_one]
          have hval4' : frobSq4 (fun i₁ i₂ p₁ p₂ =>
              (Y.b4 0).val i₁ i₂ p₁ p₂ - ((sharpIntFamily m hm).b4 0).val i₁ i₂ p₁ p₂) =
              frobSq4 (fun i₁ i₂ p₁ p₂ =>
                (Y.b4 0).val i₁ i₂ p₁ p₂ - selfFourInt i₁ i₂ p₁ p₂) := rfl
          rw [hval4']
          linarith
        have hd_sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdist 2
        unfold stackNorm at hd_sq
        rw [Real.sq_sqrt (stackSqNorm_nonneg _)] at hd_sq
        exact hle.trans hd_sq
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hδ0.le] at hrt
    let f_m : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have hm_self_bound : ‖(T f_m).b‖ ≤ 4 * δ * (T f_m).frobNorm ∧
        ‖(T f_m).c‖ ≤ 4 * δ * (T f_m).frobNorm := by
      have hact := hker.2 0 0 1 (by decide) trivial trivial
      have hslot0 : (Y.b4 0).slotVertex 0 = f_m := by
        unfold Block4.slotVertex; rw [(hY4 0).1]; rfl
      have hslot1 : (Y.b4 0).slotVertex 1 = f_m := by
        unfold Block4.slotVertex; rw [(hY4 0).2.1]; rfl
      rw [hslot0, hslot1] at hact
      let E4 : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ := fun i₁ i₂ p₁ p₂ =>
        (Y.b4 0).val i₁ i₂ p₁ p₂ - selfFourInt i₁ i₂ p₁ p₂
      have hE4_norm : ∀ i₁ i₂ p₁ p₂, ‖E4 i₁ i₂ p₁ p₂‖ ≤ δ := fun i₁ i₂ p₁ p₂ =>
        (norm_entry_le_frobNorm4 E4 i₁ i₂ p₁ p₂).trans hb4_err
      have hcomp_diff : ∀ i₁ i₂ p₁ p₂ : Fin 2,
          actLeg1 (T f_m).toMat selfFourInt i₁ i₂ p₁ p₂ -
            actLeg2 (T f_m).toMat selfFourInt i₁ i₂ p₁ p₂ =
          actLeg2 (T f_m).toMat E4 i₁ i₂ p₁ p₂ - actLeg1 (T f_m).toMat E4 i₁ i₂ p₁ p₂ := by
        intro i₁ i₂ p₁ p₂
        have heq := congrFun (congrFun (congrFun (congrFun hact i₁) i₂) p₁) p₂
        unfold actBlock4Slot at heq
        unfold actLeg1 actLeg2 at heq ⊢
        unfold E4
        simp only [Fin.sum_univ_two, Fin.isValue] at heq ⊢
        linear_combination heq
      have hT_entry_le : ∀ i j, ‖(T f_m).toMat i j‖ ≤ (T f_m).frobNorm := fun i j => by
        unfold Traceless2C.frobNorm; rw [(T f_m).frobSq_eq_frobSq2C]
        exact norm_entry_le_frobNorm2C _ i j
      have hE_entry_le : ∀ i₁ i₂ p₁ p₂,
          ‖actLeg2 (T f_m).toMat E4 i₁ i₂ p₁ p₂ - actLeg1 (T f_m).toMat E4 i₁ i₂ p₁ p₂‖ ≤
            4 * δ * (T f_m).frobNorm := by
        intro i₁ i₂ p₁ p₂
        unfold actLeg2 actLeg1
        simp only [Fin.sum_univ_two, Fin.isValue]
        have b1 := mul_le_mul (hT_entry_le i₂ 0) (hE4_norm i₁ 0 p₁ p₂) (norm_nonneg _)
          (Real.sqrt_nonneg _)
        have b2 := mul_le_mul (hT_entry_le i₂ 1) (hE4_norm i₁ 1 p₁ p₂) (norm_nonneg _)
          (Real.sqrt_nonneg _)
        have b3 := mul_le_mul (hT_entry_le i₁ 0) (hE4_norm 0 i₂ p₁ p₂) (norm_nonneg _)
          (Real.sqrt_nonneg _)
        have b4 := mul_le_mul (hT_entry_le i₁ 1) (hE4_norm 1 i₂ p₁ p₂) (norm_nonneg _)
          (Real.sqrt_nonneg _)
        have ht1 : ‖(T f_m).toMat i₂ 0 * E4 i₁ 0 p₁ p₂ + (T f_m).toMat i₂ 1 * E4 i₁ 1 p₁ p₂ -
            ((T f_m).toMat i₁ 0 * E4 0 i₂ p₁ p₂ + (T f_m).toMat i₁ 1 * E4 1 i₂ p₁ p₂)‖ ≤
            ‖(T f_m).toMat i₂ 0‖ * ‖E4 i₁ 0 p₁ p₂‖ + ‖(T f_m).toMat i₂ 1‖ * ‖E4 i₁ 1 p₁ p₂‖ +
            ‖(T f_m).toMat i₁ 0‖ * ‖E4 0 i₂ p₁ p₂‖ + ‖(T f_m).toMat i₁ 1‖ * ‖E4 1 i₂ p₁ p₂‖ := by
          calc
            _ ≤ ‖(T f_m).toMat i₂ 0 * E4 i₁ 0 p₁ p₂ + (T f_m).toMat i₂ 1 * E4 i₁ 1 p₁ p₂‖ +
                ‖(T f_m).toMat i₁ 0 * E4 0 i₂ p₁ p₂ + (T f_m).toMat i₁ 1 * E4 1 i₂ p₁ p₂‖ :=
                  norm_sub_le _ _
            _ ≤ (‖(T f_m).toMat i₂ 0 * E4 i₁ 0 p₁ p₂‖ +
                  ‖(T f_m).toMat i₂ 1 * E4 i₁ 1 p₁ p₂‖) +
                (‖(T f_m).toMat i₁ 0 * E4 0 i₂ p₁ p₂‖ +
                  ‖(T f_m).toMat i₁ 1 * E4 1 i₂ p₁ p₂‖) :=
                  add_le_add (norm_add_le _ _) (norm_add_le _ _)
            _ = _ := by simp only [norm_mul]; ring
        linarith
      have hb_bd : ‖(T f_m).b‖ ≤ 4 * δ * (T f_m).frobNorm := by
        have hlhs : actLeg1 (T f_m).toMat selfFourInt 0 1 1 1 -
            actLeg2 (T f_m).toMat selfFourInt 0 1 1 1 = (T f_m).b := by
          unfold actLeg1 actLeg2 Traceless2C.toMat selfFourInt mat2C
          simp only [Fin.sum_univ_two, Fin.isValue, mul_one, mul_zero, add_zero, zero_add,
            sub_zero]
        have hb := hE_entry_le 0 1 1 1
        rw [← hcomp_diff 0 1 1 1, hlhs] at hb
        exact hb
      have hc_bd : ‖(T f_m).c‖ ≤ 4 * δ * (T f_m).frobNorm := by
        have hlhs : actLeg1 (T f_m).toMat selfFourInt 1 0 0 0 -
            actLeg2 (T f_m).toMat selfFourInt 1 0 0 0 = (T f_m).c := by
          unfold actLeg1 actLeg2 Traceless2C.toMat selfFourInt mat2C
          simp only [Fin.sum_univ_two, Fin.isValue, mul_one, mul_zero, add_zero, sub_zero]
        have hb := hE_entry_le 1 0 0 0
        rw [← hcomp_diff 1 0 0 0, hlhs] at hb
        exact hb
      exact ⟨hb_bd, hc_bd⟩
    let Msq : ℕ → ℝ := fun k =>
      ∑ j : Fin (m + 1), if k ≤ j.1 then (T j).frobSq else 0
    let M : ℕ → ℝ := fun k => Real.sqrt (Msq k)
    have hMsq_nn : ∀ k, 0 ≤ Msq k := fun k =>
      Finset.sum_nonneg (fun j _ => by
        by_cases hk : k ≤ j.1
        · have hi : (if k ≤ j.1 then (T j).frobSq else 0) = (T j).frobSq := by simp [hk]
          rw [hi]; exact Traceless2C.frobSq_nonneg _
        · have hi : (if k ≤ j.1 then (T j).frobSq else 0) = 0 := by simp [hk]
          rw [hi])
    have hM_nn : ∀ k, 0 ≤ M k := fun k => Real.sqrt_nonneg _
    have hMsq_mono : ∀ {a b : ℕ}, a ≤ b → Msq b ≤ Msq a := fun {a b} hab => by
      unfold Msq
      apply Finset.sum_le_sum
      intro j _
      by_cases hb : b ≤ j.1
      · have ha : a ≤ j.1 := hab.trans hb
        have hia : (if a ≤ j.1 then (T j).frobSq else 0) = (T j).frobSq := by simp [ha]
        have hib : (if b ≤ j.1 then (T j).frobSq else 0) = (T j).frobSq := by simp [hb]
        rw [hia, hib]
      · have hib : (if b ≤ j.1 then (T j).frobSq else 0) = 0 := by simp [hb]
        rw [hib]
        by_cases ha : a ≤ j.1
        · have hia : (if a ≤ j.1 then (T j).frobSq else 0) = (T j).frobSq := by simp [ha]
          rw [hia]; exact Traceless2C.frobSq_nonneg _
        · have hia : (if a ≤ j.1 then (T j).frobSq else 0) = 0 := by simp [ha]
          rw [hia]
    have hM_mono : ∀ {a b : ℕ}, a ≤ b → M b ≤ M a := fun hab =>
      Real.sqrt_le_sqrt (hMsq_mono hab)
    have hfrob_le_M : ∀ (k : ℕ) (j : Fin (m + 1)), k ≤ j.1 → (T j).frobNorm ≤ M k := by
      intro k j hkj
      unfold Traceless2C.frobNorm M
      apply Real.sqrt_le_sqrt
      unfold Msq
      have hterm := Finset.single_le_sum (f := fun l : Fin (m + 1) =>
        if k ≤ l.1 then (T l).frobSq else 0) (fun l _ => by
        by_cases hl : k ≤ l.1
        · have hi : (if k ≤ l.1 then (T l).frobSq else 0) = (T l).frobSq := by simp [hl]
          rw [hi]; exact Traceless2C.frobSq_nonneg _
        · have hi : (if k ≤ l.1 then (T l).frobSq else 0) = 0 := by simp [hl]
          rw [hi]) (Finset.mem_univ j)
      have hij : (if k ≤ j.1 then (T j).frobSq else 0) = (T j).frobSq := by simp [hkj]
      rwa [hij] at hterm
    have hedge_diff : ∀ (j : Fin m),
        frobNorm2C (fun a b =>
          cMatMul (T ⟨j.1, by omega⟩).toMat ((sharpIntFamily m hm).b2 j).val a b -
          cMatMul ((sharpIntFamily m hm).b2 j).val
            (adjoint2C (T ⟨j.1 + 1, by omega⟩).toMat) a b) ≤ 2 * δ * M j.1 := by
      intro j
      have hb2 := hker.1 j trivial trivial
      have hpv : (Y.b2 j).fPos = ⟨j.1, by omega⟩ := by
        rw [(hY2 j).1]; rfl
      have hnv : (Y.b2 j).fNeg = ⟨j.1 + 1, by omega⟩ := by
        rw [(hY2 j).2]; rfl
      rw [hpv, hnv] at hb2
      let L0 : Fin 2 → Fin 2 → ℂ := ((sharpIntFamily m hm).b2 j).val
      let E2 : Fin 2 → Fin 2 → ℂ := fun a b => (Y.b2 j).val a b - L0 a b
      have hdiff : (fun a b => cMatMul (T ⟨j.1, by omega⟩).toMat L0 a b -
          cMatMul L0 (adjoint2C (T ⟨j.1 + 1, by omega⟩).toMat) a b) =
          (fun a b => cMatMul E2 (adjoint2C (T ⟨j.1 + 1, by omega⟩).toMat) a b -
            cMatMul (T ⟨j.1, by omega⟩).toMat E2 a b) := by
        funext a b
        have heq := congrFun (congrFun hb2 a) b
        unfold E2
        unfold cMatMul at heq ⊢
        unfold L0
        simp only [Fin.sum_univ_two, Fin.isValue] at heq ⊢
        linear_combination heq
      change frobNorm2C (fun a b => cMatMul (T ⟨j.1, by omega⟩).toMat L0 a b -
          cMatMul L0 (adjoint2C (T ⟨j.1 + 1, by omega⟩).toMat) a b) ≤ 2 * δ * M j.1
      rw [hdiff]
      have h1 : frobNorm2C (cMatMul E2 (adjoint2C (T ⟨j.1 + 1, by omega⟩).toMat)) ≤
          frobNorm2C E2 * (T ⟨j.1 + 1, by omega⟩).frobNorm := by
        have := frobNorm2C_cMatMul_le E2 (adjoint2C (T ⟨j.1 + 1, by omega⟩).toMat)
        have hadj : frobNorm2C (adjoint2C (T ⟨j.1 + 1, by omega⟩).toMat) =
            (T ⟨j.1 + 1, by omega⟩).frobNorm := by
          unfold frobNorm2C Traceless2C.frobNorm
          rw [frobSq2C_adjoint2C, (T ⟨j.1 + 1, by omega⟩).frobSq_eq_frobSq2C]
        rwa [hadj] at this
      have h2 : frobNorm2C (cMatMul (T ⟨j.1, by omega⟩).toMat E2) ≤
          (T ⟨j.1, by omega⟩).frobNorm * frobNorm2C E2 := by
        have := frobNorm2C_cMatMul_le (T ⟨j.1, by omega⟩).toMat E2
        have htf : frobNorm2C (T ⟨j.1, by omega⟩).toMat = (T ⟨j.1, by omega⟩).frobNorm := by
          unfold frobNorm2C Traceless2C.frobNorm
          rw [(T ⟨j.1, by omega⟩).frobSq_eq_frobSq2C]
        rwa [htf] at this
      have hE2_le : frobNorm2C E2 ≤ δ := hb2_err j
      have ht1_le : (T ⟨j.1 + 1, by omega⟩).frobNorm ≤ M j.1 :=
        hfrob_le_M j.1 ⟨j.1 + 1, by omega⟩ (Nat.le_succ _)
      have ht0_le : (T ⟨j.1, by omega⟩).frobNorm ≤ M j.1 :=
        hfrob_le_M j.1 ⟨j.1, by omega⟩ (le_refl _)
      have hm1 : frobNorm2C E2 * (T ⟨j.1 + 1, by omega⟩).frobNorm ≤ δ * M j.1 :=
        mul_le_mul hE2_le ht1_le (Real.sqrt_nonneg _) hδ0.le
      have hm2 : (T ⟨j.1, by omega⟩).frobNorm * frobNorm2C E2 ≤ M j.1 * δ :=
        mul_le_mul ht0_le hE2_le (Real.sqrt_nonneg _) (hM_nn _)
      have htri : frobNorm2C (fun a b =>
          cMatMul E2 (adjoint2C (T ⟨j.1 + 1, by omega⟩).toMat) a b -
            cMatMul (T ⟨j.1, by omega⟩).toMat E2 a b) ≤
          frobNorm2C (cMatMul E2 (adjoint2C (T ⟨j.1 + 1, by omega⟩).toMat)) +
            frobNorm2C (cMatMul (T ⟨j.1, by omega⟩).toMat E2) := by
        have hadd := frobNorm2C_add_le
          (cMatMul E2 (adjoint2C (T ⟨j.1 + 1, by omega⟩).toMat))
          (fun a b => -cMatMul (T ⟨j.1, by omega⟩).toMat E2 a b)
        have hneg : frobNorm2C (fun a b => -cMatMul (T ⟨j.1, by omega⟩).toMat E2 a b) =
            frobNorm2C (cMatMul (T ⟨j.1, by omega⟩).toMat E2) := by
          unfold frobNorm2C frobSq2C
          simp only [Complex.normSq_neg]
        rw [hneg] at hadd
        convert hadd using 2
      linarith
    have hlast_bds :
        ‖(T ⟨m - 1, by omega⟩).c‖ ≤ 2 * δ * M (m - 1) ∧
        ‖(T f_m).p‖ ≤ 6 * δ * M (m - 1) ∧
        ‖(T ⟨m - 1, by omega⟩).p‖ ≤ 6 * δ * M (m - 1) := by
      let idx_last : Fin m := ⟨m - 1, by omega⟩
      have hdf := hedge_diff idx_last
      have hval : ((sharpIntFamily m hm).b2 idx_last).val = cafLastIntMat := by
        unfold sharpIntFamily
        have heq : idx_last.1 + 1 = m := by simp [idx_last]; omega
        simp only [heq, ite_true]
      rw [hval] at hdf
      have hentry : ∀ a b, ‖cMatMul (T ⟨m - 1, by omega⟩).toMat cafLastIntMat a b -
          cMatMul cafLastIntMat (adjoint2C (T f_m).toMat) a b‖ ≤ 2 * δ * M (m - 1) := by
        intro a b
        have hle := (norm_entry_le_frobNorm2C _ a b).trans hdf
        have hf1 : (⟨idx_last.1, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ := rfl
        have hf2 : (⟨idx_last.1 + 1, Nat.succ_lt_succ idx_last.isLt⟩ : Fin (m + 1)) = f_m :=
          Fin.ext (by simp [idx_last, f_m]; omega)
        simpa only [hf1, hf2] using hle
      have hc_last : ‖(T ⟨m - 1, by omega⟩).c‖ ≤ 2 * δ * M (m - 1) := by
        have h10 := hentry 1 0
        unfold cMatMul cafLastIntMat adjoint2C Traceless2C.toMat mat2C at h10
        simp only [Fin.sum_univ_two, Fin.isValue, mul_one, mul_zero, zero_mul, add_zero,
          sub_zero] at h10
        exact h10
      have h00 : ‖(T ⟨m - 1, by omega⟩).p -
          (starRingEnd ℂ (T f_m).p + starRingEnd ℂ (T f_m).b)‖ ≤ 2 * δ * M (m - 1) := by
        have h := hentry 0 0
        unfold cMatMul cafLastIntMat adjoint2C Traceless2C.toMat mat2C at h
        simp only [Fin.sum_univ_two, Fin.isValue, mul_zero, add_zero] at h
        have heq : (T ⟨m - 1, by omega⟩).p -
            (starRingEnd ℂ (T f_m).p + starRingEnd ℂ (T f_m).b) =
            (T ⟨m - 1, by omega⟩).p * 1 -
              (1 * starRingEnd ℂ (T f_m).p + 1 * starRingEnd ℂ (T f_m).b) := by ring
        rwa [← heq] at h
      have h01 : ‖(T ⟨m - 1, by omega⟩).p -
          (starRingEnd ℂ (T f_m).c - starRingEnd ℂ (T f_m).p)‖ ≤ 2 * δ * M (m - 1) := by
        have h := hentry 0 1
        unfold cMatMul cafLastIntMat adjoint2C Traceless2C.toMat mat2C at h
        simp only [Fin.sum_univ_two, Fin.isValue, mul_zero, add_zero, map_neg] at h
        have heq : (T ⟨m - 1, by omega⟩).p -
            (starRingEnd ℂ (T f_m).c - starRingEnd ℂ (T f_m).p) =
            (T ⟨m - 1, by omega⟩).p * 1 -
              (1 * starRingEnd ℂ (T f_m).c + 1 * -starRingEnd ℂ (T f_m).p) := by ring
        rwa [← heq] at h
      have hfm_le : (T f_m).frobNorm ≤ M (m - 1) :=
        hfrob_le_M (m - 1) f_m (by simp [f_m])
      have hbm : ‖(T f_m).b‖ ≤ 4 * δ * M (m - 1) :=
        hm_self_bound.1.trans (mul_le_mul_of_nonneg_left hfm_le (by positivity))
      have hcm : ‖(T f_m).c‖ ≤ 4 * δ * M (m - 1) :=
        hm_self_bound.2.trans (mul_le_mul_of_nonneg_left hfm_le (by positivity))
      have hpm : ‖(T f_m).p‖ ≤ 6 * δ * M (m - 1) := by
        have h2p : ‖(2 : ℂ) * starRingEnd ℂ (T f_m).p‖ ≤
            ‖((T ⟨m - 1, by omega⟩).p - (starRingEnd ℂ (T f_m).c - starRingEnd ℂ (T f_m).p)) -
              ((T ⟨m - 1, by omega⟩).p - (starRingEnd ℂ (T f_m).p + starRingEnd ℂ (T f_m).b))‖ +
            ‖starRingEnd ℂ (T f_m).b‖ + ‖starRingEnd ℂ (T f_m).c‖ := by
          have hid : (2 : ℂ) * starRingEnd ℂ (T f_m).p =
              (((T ⟨m - 1, by omega⟩).p - (starRingEnd ℂ (T f_m).c - starRingEnd ℂ (T f_m).p)) -
              ((T ⟨m - 1, by omega⟩).p - (starRingEnd ℂ (T f_m).p + starRingEnd ℂ (T f_m).b))) -
              starRingEnd ℂ (T f_m).b + starRingEnd ℂ (T f_m).c := by ring
          rw [hid]
          exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (le_refl _))
        have hsub : ‖((T ⟨m - 1, by omega⟩).p -
              (starRingEnd ℂ (T f_m).c - starRingEnd ℂ (T f_m).p)) -
            ((T ⟨m - 1, by omega⟩).p - (starRingEnd ℂ (T f_m).p + starRingEnd ℂ (T f_m).b))‖ ≤
            4 * δ * M (m - 1) := (norm_sub_le _ _).trans (by linarith)
        rw [norm_mul, Complex.norm_conj] at h2p
        have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [hn2, Complex.norm_conj, Complex.norm_conj] at h2p
        linarith
      have hpm1 : ‖(T ⟨m - 1, by omega⟩).p‖ ≤ 6 * δ * M (m - 1) := by
        have h2p : ‖(2 : ℂ) * (T ⟨m - 1, by omega⟩).p‖ ≤
            ‖((T ⟨m - 1, by omega⟩).p - (starRingEnd ℂ (T f_m).p + starRingEnd ℂ (T f_m).b)) +
              ((T ⟨m - 1, by omega⟩).p - (starRingEnd ℂ (T f_m).c - starRingEnd ℂ (T f_m).p))‖ +
            ‖starRingEnd ℂ (T f_m).b‖ + ‖starRingEnd ℂ (T f_m).c‖ := by
          have hid : (2 : ℂ) * (T ⟨m - 1, by omega⟩).p =
              (((T ⟨m - 1, by omega⟩).p - (starRingEnd ℂ (T f_m).p + starRingEnd ℂ (T f_m).b)) +
              ((T ⟨m - 1, by omega⟩).p - (starRingEnd ℂ (T f_m).c - starRingEnd ℂ (T f_m).p))) +
              starRingEnd ℂ (T f_m).b + starRingEnd ℂ (T f_m).c := by ring
          rw [hid]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
        have hadd : ‖((T ⟨m - 1, by omega⟩).p -
              (starRingEnd ℂ (T f_m).p + starRingEnd ℂ (T f_m).b)) +
            ((T ⟨m - 1, by omega⟩).p - (starRingEnd ℂ (T f_m).c - starRingEnd ℂ (T f_m).p))‖ ≤
            4 * δ * M (m - 1) := (norm_add_le _ _).trans (by linarith)
        rw [norm_mul] at h2p
        have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [hn2, Complex.norm_conj, Complex.norm_conj] at h2p
        linarith
      exact ⟨hc_last, hpm, hpm1⟩
    have hcaf_bds : ∀ (j : Fin m), j.1 + 1 < m →
        ‖(T ⟨j.1 + 1, by omega⟩).b‖ ≤ 2 * δ * M j.1 ∧
        ‖(T ⟨j.1, by omega⟩).c‖ ≤ 2 * δ * M j.1 ∧
        ‖(T ⟨j.1, by omega⟩).p + starRingEnd ℂ (T ⟨j.1 + 1, by omega⟩).p‖ ≤ 2 * δ * M j.1 := by
      intro j hj
      have hdf := hedge_diff j
      have hne : j.1 + 1 ≠ m := by omega
      have hval : ((sharpIntFamily m hm).b2 j).val = cafEdgeMat := by
        unfold sharpIntFamily
        simp only [hne, ite_false]
      rw [hval] at hdf
      have hentry : ∀ a b, ‖cMatMul (T ⟨j.1, by omega⟩).toMat cafEdgeMat a b -
          cMatMul cafEdgeMat (adjoint2C (T ⟨j.1 + 1, by omega⟩).toMat) a b‖ ≤ 2 * δ * M j.1 :=
        fun a b => (norm_entry_le_frobNorm2C _ a b).trans hdf
      have hb_bd : ‖(T ⟨j.1 + 1, by omega⟩).b‖ ≤ 2 * δ * M j.1 := by
        have h00 := hentry 0 0
        unfold cMatMul cafEdgeMat adjoint2C Traceless2C.toMat mat2C at h00
        simp only [Fin.sum_univ_two, Fin.isValue, mul_zero, zero_mul, one_mul, add_zero, zero_add,
          zero_sub] at h00
        rwa [norm_neg, Complex.norm_conj] at h00
      have hc_bd : ‖(T ⟨j.1, by omega⟩).c‖ ≤ 2 * δ * M j.1 := by
        have h11 := hentry 1 1
        unfold cMatMul cafEdgeMat adjoint2C Traceless2C.toMat mat2C at h11
        simp only [Fin.sum_univ_two, Fin.isValue, mul_zero, zero_mul, mul_one, add_zero,
          sub_zero] at h11
        exact h11
      have hp_bd : ‖(T ⟨j.1, by omega⟩).p + starRingEnd ℂ (T ⟨j.1 + 1, by omega⟩).p‖ ≤
          2 * δ * M j.1 := by
        have h01 := hentry 0 1
        unfold cMatMul cafEdgeMat adjoint2C Traceless2C.toMat mat2C at h01
        simp only [Fin.sum_univ_two, Fin.isValue, mul_zero, zero_mul, mul_one, one_mul, add_zero,
          zero_add, map_neg] at h01
        have heq : (T ⟨j.1, by omega⟩).p - -starRingEnd ℂ (T ⟨j.1 + 1, by omega⟩).p =
            (T ⟨j.1, by omega⟩).p + starRingEnd ℂ (T ⟨j.1 + 1, by omega⟩).p := by ring
        rwa [heq] at h01
      exact ⟨hb_bd, hc_bd, hp_bd⟩
    have hstep_sq : ∀ k : ℕ, k < m → Msq (k + 1) ≤ C_step ^ 2 * δ ^ 2 * Msq k := by
      intro k hk
      have hp_back : ∀ d : ℕ, d ≤ m → k ≤ m - d →
          ‖(T ⟨m - d, by omega⟩).p‖ ≤ (2 * (d : ℝ) + 6) * δ * M k := by
        intro d
        induction d with
        | zero =>
          intro _ _
          have hm_idx : (⟨m - 0, by omega⟩ : Fin (m + 1)) = f_m := Fin.ext (Nat.sub_zero m)
          rw [hm_idx]
          have hmono : M (m - 1) ≤ M k := hM_mono (by omega)
          have h6dm : 6 * δ * M (m - 1) ≤ 6 * δ * M k :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
          have h1 := hlast_bds.2.1.trans h6dm
          have h2 : (2 * ((0 : ℕ) : ℝ) + 6) * δ * M k = 6 * δ * M k := by norm_num
          linarith
        | succ d ih =>
          intro hd hkd
          have hd_le : d ≤ m := Nat.le_of_succ_le hd
          have hkd_prev : k ≤ m - d := by omega
          have hih := ih hd_le hkd_prev
          by_cases hd0 : d = 0
          · subst hd0
            have hm1_idx : (⟨m - (0 + 1), by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ := rfl
            rw [hm1_idx]
            have hmono : M (m - 1) ≤ M k := hM_mono (by omega)
            have h6dm : 6 * δ * M (m - 1) ≤ 6 * δ * M k :=
              mul_le_mul_of_nonneg_left hmono (by positivity)
            have h1 := hlast_bds.2.2.trans h6dm
            have h2 : (2 * ((0 + 1 : ℕ) : ℝ) + 6) * δ * M k = 8 * δ * M k := by norm_num
            have hdm_nn : 0 ≤ δ * M k := mul_nonneg hδ0.le (hM_nn _)
            linarith
          · have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
            let idx : Fin m := ⟨m - (d + 1), by omega⟩
            have hlt : idx.1 + 1 < m := by simp [idx]; omega
            have he := (hcaf_bds idx hlt).2.2
            have hmono : M idx.1 ≤ M k := hM_mono (by simp [idx]; omega)
            have hed : ‖(T ⟨m - (d + 1), by omega⟩).p + starRingEnd ℂ (T ⟨m - d, by omega⟩).p‖ ≤
                2 * δ * M k := by
              have hidx_eq1 : (⟨idx.1, by omega⟩ : Fin (m + 1)) = ⟨m - (d + 1), by omega⟩ := rfl
              have hidx_eq2 : (⟨idx.1 + 1, Nat.succ_lt_succ idx.isLt⟩ : Fin (m + 1)) =
                ⟨m - d, by omega⟩ :=
                Fin.ext (by simp [idx]; omega)
              rw [hidx_eq1, hidx_eq2] at he
              have h2dm : 2 * δ * M idx.1 ≤ 2 * δ * M k :=
                mul_le_mul_of_nonneg_left hmono (by positivity)
              exact he.trans h2dm
            have htri : ‖(T ⟨m - (d + 1), by omega⟩).p‖ ≤
                ‖(T ⟨m - (d + 1), by omega⟩).p + starRingEnd ℂ (T ⟨m - d, by omega⟩).p‖ +
                ‖starRingEnd ℂ (T ⟨m - d, by omega⟩).p‖ := by
              calc
                _ = ‖((T ⟨m - (d + 1), by omega⟩).p + starRingEnd ℂ (T ⟨m - d, by omega⟩).p) -
                    starRingEnd ℂ (T ⟨m - d, by omega⟩).p‖ := by ring_nf
                _ ≤ _ := norm_sub_le _ _
            rw [Complex.norm_conj] at htri
            have hcast : (2 * ((d + 1 : ℕ) : ℝ) + 6) * δ * M k =
                2 * δ * M k + (2 * (d : ℝ) + 6) * δ * M k := by
              push_cast; ring
            linarith
      have hterm_bd : ∀ j : Fin (m + 1), k + 1 ≤ j.1 →
          (T j).frobSq ≤ (2 * C_p ^ 2 + 32) * δ ^ 2 * Msq k := by
        intro j hkj
        have hjp : ‖(T j).p‖ ≤ C_p * δ * M k := by
          have hd_le : m - j.1 ≤ m := Nat.sub_le m j.1
          have hkd : k ≤ m - (m - j.1) := by omega
          have hpb := hp_back (m - j.1) hd_le hkd
          have hj_eq : (⟨m - (m - j.1), by omega⟩ : Fin (m + 1)) = j :=
            Fin.ext (by simp; omega)
          rw [hj_eq] at hpb
          have hdm : ((m - j.1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m j.1)
          have hle_cp : 2 * ((m - j.1 : ℕ) : ℝ) + 6 ≤ C_p := by unfold C_p; linarith
          have hm1 : (2 * ((m - j.1 : ℕ) : ℝ) + 6) * δ * M k ≤ C_p * δ * M k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_cp hδ0.le) (hM_nn _)
          exact hpb.trans hm1
        have hjb : ‖(T j).b‖ ≤ 4 * δ * M k := by
          by_cases hjm : j.1 < m
          · let idx : Fin m := ⟨j.1 - 1, by omega⟩
            have hlt : idx.1 + 1 < m := by simp [idx]; omega
            have he := (hcaf_bds idx hlt).1
            have hj_eq : (⟨idx.1 + 1, by omega⟩ : Fin (m + 1)) = j :=
              Fin.ext (by simp [idx]; omega)
            rw [hj_eq] at he
            have hmono : M idx.1 ≤ M k := hM_mono (by simp [idx]; omega)
            have h2dm : 2 * δ * M idx.1 ≤ 2 * δ * M k :=
              mul_le_mul_of_nonneg_left hmono (by positivity)
            have h4dm : 2 * δ * M k ≤ 4 * δ * M k := by
              have hdm_nn : 0 ≤ δ * M k := mul_nonneg hδ0.le (hM_nn _)
              linarith
            exact he.trans (h2dm.trans h4dm)
          · have hjm_eq : j = f_m := Fin.ext (by simp [f_m]; omega)
            rw [hjm_eq]
            have h1 : ‖(T f_m).b‖ ≤ 4 * δ * (T f_m).frobNorm := hm_self_bound.1
            have h2 : (T f_m).frobNorm ≤ M k := hfrob_le_M k f_m (by omega)
            exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        have hjc : ‖(T j).c‖ ≤ 4 * δ * M k := by
          by_cases hjm1 : j.1 + 1 < m
          · let idx : Fin m := ⟨j.1, by omega⟩
            have he := (hcaf_bds idx hjm1).2.1
            have hmono : M idx.1 ≤ M k := hM_mono (by simp [idx]; omega)
            have h2dm : 2 * δ * M idx.1 ≤ 2 * δ * M k :=
              mul_le_mul_of_nonneg_left hmono (by positivity)
            have h4dm : 2 * δ * M k ≤ 4 * δ * M k := by
              have hdm_nn : 0 ≤ δ * M k := mul_nonneg hδ0.le (hM_nn _)
              linarith
            have hidx_eq : (⟨idx.1, by omega⟩ : Fin (m + 1)) = j := Fin.ext rfl
            rw [hidx_eq] at he
            exact he.trans (h2dm.trans h4dm)
          · by_cases hjm : j.1 < m
            · have hj_eq : j = ⟨m - 1, by omega⟩ := Fin.ext (by simp; omega)
              rw [hj_eq]
              have hmono : M (m - 1) ≤ M k := hM_mono (by omega)
              have h2dm : 2 * δ * M (m - 1) ≤ 2 * δ * M k :=
                mul_le_mul_of_nonneg_left hmono (by positivity)
              have h4dm : 2 * δ * M k ≤ 4 * δ * M k := by
                have hdm_nn : 0 ≤ δ * M k := mul_nonneg hδ0.le (hM_nn _)
                linarith
              exact hlast_bds.1.trans (h2dm.trans h4dm)
            · have hjm_eq : j = f_m := Fin.ext (by simp [f_m]; omega)
              rw [hjm_eq]
              have h1 : ‖(T f_m).c‖ ≤ 4 * δ * (T f_m).frobNorm := hm_self_bound.2
              have h2 : (T f_m).frobNorm ≤ M k := hfrob_le_M k f_m (by omega)
              exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        have hp2 : Complex.normSq (T j).p ≤ C_p ^ 2 * δ ^ 2 * Msq k := by
          rw [Complex.normSq_eq_norm_sq]
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hjp 2
          calc
            ‖(T j).p‖ ^ 2 ≤ (C_p * δ * M k) ^ 2 := hsq
            _ = C_p ^ 2 * δ ^ 2 * (M k) ^ 2 := by ring
            _ = C_p ^ 2 * δ ^ 2 * Msq k := by
              unfold M; rw [Real.sq_sqrt (hMsq_nn k)]
        have hb2 : Complex.normSq (T j).b ≤ 16 * δ ^ 2 * Msq k := by
          rw [Complex.normSq_eq_norm_sq]
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hjb 2
          calc
            ‖(T j).b‖ ^ 2 ≤ (4 * δ * M k) ^ 2 := hsq
            _ = 16 * δ ^ 2 * (M k) ^ 2 := by ring
            _ = 16 * δ ^ 2 * Msq k := by
              unfold M; rw [Real.sq_sqrt (hMsq_nn k)]
        have hc2 : Complex.normSq (T j).c ≤ 16 * δ ^ 2 * Msq k := by
          rw [Complex.normSq_eq_norm_sq]
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hjc 2
          calc
            ‖(T j).c‖ ^ 2 ≤ (4 * δ * M k) ^ 2 := hsq
            _ = 16 * δ ^ 2 * (M k) ^ 2 := by ring
            _ = 16 * δ ^ 2 * Msq k := by
              unfold M; rw [Real.sq_sqrt (hMsq_nn k)]
        unfold Traceless2C.frobSq
        linarith
      have hsum_le : Msq (k + 1) ≤
          ∑ _j : Fin (m + 1), (2 * C_p ^ 2 + 32) * δ ^ 2 * Msq k := by
        unfold Msq
        apply Finset.sum_le_sum
        intro j _
        by_cases hkj : k + 1 ≤ j.1
        · have hi : (if k + 1 ≤ j.1 then (T j).frobSq else 0) = (T j).frobSq := by simp [hkj]
          rw [hi]; exact hterm_bd j hkj
        · have hi : (if k + 1 ≤ j.1 then (T j).frobSq else 0) = 0 := by simp [hkj]
          rw [hi]
          exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg δ)) (hMsq_nn k)
      have hcs_sq : C_step ^ 2 = ((m : ℝ) + 1) * (2 * C_p ^ 2 + 32) := by
        unfold C_step
        rw [Real.sq_sqrt (by positivity)]
      calc
        Msq (k + 1) ≤ ∑ _j : Fin (m + 1), (2 * C_p ^ 2 + 32) * δ ^ 2 * Msq k := hsum_le
        _ = ((m : ℝ) + 1) * ((2 * C_p ^ 2 + 32) * δ ^ 2 * Msq k) := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; ring
        _ = C_step ^ 2 * δ ^ 2 * Msq k := by rw [hcs_sq]; ring
    have hstep_sqrt : ∀ k : ℕ, k < m → M (k + 1) ≤ C_step * δ * M k := by
      intro k hk
      unfold M
      have hrt := Real.sqrt_le_sqrt (hstep_sq k hk)
      have hsq_eq : Real.sqrt (C_step ^ 2 * δ ^ 2 * Msq k) = C_step * δ * Real.sqrt (Msq k) := by
        rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hCs_pos.le, Real.sqrt_sq hδ0.le]
      rwa [hsq_eq] at hrt
    have hchain : ∀ k : ℕ, k ≤ m → M k ≤ (C_step * δ) ^ k * M 0 := by
      intro k
      induction k with
      | zero => intro _; norm_num
      | succ k ih =>
        intro hk
        have h1 : M (k + 1) ≤ C_step * δ * M k := hstep_sqrt k hk
        have h2 : M k ≤ (C_step * δ) ^ k * M 0 := ih (Nat.le_of_succ_le hk)
        have h3 : C_step * δ * M k ≤ C_step * δ * ((C_step * δ) ^ k * M 0) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hCs_pos.le hδ0.le)
        calc
          M (k + 1) ≤ C_step * δ * ((C_step * δ) ^ k * M 0) := h1.trans h3
          _ = (C_step * δ) ^ (k + 1) * M 0 := by rw [pow_succ']; ring
    have hMsq_m : Msq m = (T f_m).frobSq := by
      unfold Msq
      have hsingle : ∀ j : Fin (m + 1), (if m ≤ j.1 then (T j).frobSq else 0) =
          if j = f_m then (T f_m).frobSq else 0 := fun j => by
        by_cases hj : j = f_m
        · subst hj; simp [f_m]
        · have hm_lt : ¬ (m ≤ j.1) := by
            intro hle; apply hj; exact Fin.ext (by simp [f_m]; omega)
          have h1 : (if m ≤ j.1 then (T j).frobSq else 0) = 0 := by simp [hm_lt]
          have h2 : (if j = f_m then (T f_m).frobSq else 0) = 0 := by simp [hj]
          rw [h1, h2]
      rw [Finset.sum_congr rfl (fun j _ => hsingle j), Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
    have hm_low : 2 ≤ (T f_m).frobSq := by
      have hq1 : (T f_m).q = 1 := hq f_m trivial
      have hq_norm : (1 : ℝ) = ‖(T f_m).p ^ 2 + (T f_m).b * (T f_m).c‖ := by
        have h1 := congrArg norm hq1
        unfold Traceless2C.q at h1
        simpa using h1.symm
      have htri : (1 : ℝ) ≤ ‖(T f_m).p‖ ^ 2 + ‖(T f_m).b‖ * ‖(T f_m).c‖ := by
        calc
          (1 : ℝ) = ‖(T f_m).p ^ 2 + (T f_m).b * (T f_m).c‖ := hq_norm
          _ ≤ ‖(T f_m).p ^ 2‖ + ‖(T f_m).b * (T f_m).c‖ := norm_add_le _ _
          _ = ‖(T f_m).p‖ ^ 2 + ‖(T f_m).b‖ * ‖(T f_m).c‖ := by rw [norm_pow, norm_mul]
      have ham_gm : 2 * ‖(T f_m).b‖ * ‖(T f_m).c‖ ≤ ‖(T f_m).b‖ ^ 2 + ‖(T f_m).c‖ ^ 2 := by
        have hsq : 0 ≤ (‖(T f_m).b‖ - ‖(T f_m).c‖) ^ 2 := sq_nonneg _
        linarith
      unfold Traceless2C.frobSq
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      linarith
    have hMm_low : Real.sqrt 2 ≤ M m := by
      unfold M
      rw [hMsq_m]
      exact Real.sqrt_le_sqrt hm_low
    have hM0_eq : M 0 = Real.sqrt (∑ k : Fin (m + 1), (T k).frobSq) := by
      unfold M Msq
      have hsum : (∑ j : Fin (m + 1), if 0 ≤ j.1 then (T j).frobSq else 0) =
          ∑ k : Fin (m + 1), (T k).frobSq := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have h0 : (0 : ℕ) ≤ j.1 := Nat.zero_le j.1
        simp only [h0, ite_true]
      rw [hsum]
    have hMm_chain := hchain m (le_refl m)
    have hpow_mul : (C_step * δ) ^ m * M 0 = C_step ^ m * δ ^ (m : ℝ) * M 0 := by
      rw [mul_pow, Real.rpow_natCast]
    have hfin : Real.sqrt 2 ≤ C_step ^ m * δ ^ (m : ℝ) * M 0 := by
      linarith [hMm_low, hMm_chain, hpow_mul]
    have hdiv : (Real.sqrt 2 / C_step ^ m) * δ ^ (-(m : ℝ)) ≤ M 0 := by
      have hCpow_pos : 0 < C_step ^ m := pow_pos hCs_pos m
      have hδpow_pos : 0 < δ ^ (m : ℝ) := Real.rpow_pos_of_pos hδ0 _
      rw [Real.rpow_neg hδ0.le]
      calc
        (Real.sqrt 2 / C_step ^ m) * (δ ^ (m : ℝ))⁻¹
            = Real.sqrt 2 / (C_step ^ m * δ ^ (m : ℝ)) := by ring
        _ ≤ (C_step ^ m * δ ^ (m : ℝ) * M 0) / (C_step ^ m * δ ^ (m : ℝ)) :=
          div_le_div_of_nonneg_right hfin (mul_nonneg hCpow_pos.le hδpow_pos.le)
        _ = M 0 := by field_simp [hCpow_pos.ne', hδpow_pos.ne']
    rwa [← hM0_eq]

end ClaimI15

/-! ## Section 6: Claim I16 — Linear Arithmetic Closure Test & Log-Linear Peeling -/

section ClaimI16

/-- Cayley-Hamilton identity `T^2 v = q(T) v` for a traceless 2x2 matrix. -/
lemma traceless_sq_mulVec (T : Traceless2C) (v : Fin 2 → ℂ) :
    mulVec2C T.toMat (mulVec2C T.toMat v) = fun i => T.q * v i := by
  funext i
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    (unfold mulVec2C Traceless2C.toMat Traceless2C.q mat2C; ring)

/-- Adjoint of a `Traceless2C` matrix as a `Traceless2C`. -/
def Traceless2C.adj (T : Traceless2C) : Traceless2C :=
  ⟨starRingEnd ℂ T.p, starRingEnd ℂ T.c, starRingEnd ℂ T.b⟩

lemma Traceless2C.adj_toMat (T : Traceless2C) :
    T.adj.toMat = adjoint2C T.toMat := by
  ext i j
  unfold Traceless2C.adj Traceless2C.toMat adjoint2C mat2C
  rcases i with ⟨_ | _ | r1, h1⟩ <;> rcases j with ⟨_ | _ | r2, h2⟩ <;>
    first | omega | (simp only [map_neg])

lemma Traceless2C.adj_q (T : Traceless2C) :
    T.adj.q = starRingEnd ℂ T.q := by
  unfold Traceless2C.adj Traceless2C.q
  simp only [map_add, map_pow, map_mul]
  ring

/-- **Claim I16 (Equation 78, Signed Rank-1 Slice Equivalence & Nilpotent Decoupling)**:
For any nonzero rank-1 slice `L = a bᴴ` (`a ≠ 0`, `b ≠ 0`) and signed sign flag `s : Bool`
(`true` uses `adjoint2C Tg.toMat`, `false` uses `Tg.toMat`):
1. `Tf L = L Rg` holds iff there exists `λ : ℂ` with `Tf a = λ a` and `(adjoint2C Rg) b = λ̄ b`.
2. Whenever either vertex is nilpotent (`Tf.q = 0 ∨ Tg.q = 0`), `λ = 0` is forced, decoupling
   the bilinear slice equation completely into the homogeneous linear equations `Tf a = 0` and
   `(adjoint2C Rg) b = 0` (`[Full General]`). -/
theorem i16_signed_slice_rank1_equiv (Tf Tg : Traceless2C) (a b : Fin 2 → ℂ)
    (ha : ∃ i₀ : Fin 2, a i₀ ≠ 0) (hb : ∃ j₀ : Fin 2, b j₀ ≠ 0) (s : Bool) :
    let L : Fin 2 → Fin 2 → ℂ := fun i j => a i * starRingEnd ℂ (b j)
    let Rg : Fin 2 → Fin 2 → ℂ := if s then adjoint2C Tg.toMat else Tg.toMat
    ((cMatMul Tf.toMat L = cMatMul L Rg) ↔
      ∃ lam : ℂ, (mulVec2C Tf.toMat a = fun i => lam * a i) ∧
        (mulVec2C (adjoint2C Rg) b = fun j => starRingEnd ℂ lam * b j)) ∧
    ((Tf.q = 0 ∨ Tg.q = 0) → cMatMul Tf.toMat L = cMatMul L Rg →
      (mulVec2C Tf.toMat a = fun _ => 0) ∧
        (mulVec2C (adjoint2C Rg) b = fun _ => 0)) := by
  intro L Rg
  have hmul_lhs : ∀ i j : Fin 2,
      cMatMul Tf.toMat L i j = mulVec2C Tf.toMat a i * starRingEnd ℂ (b j) := by
    intro i j
    unfold cMatMul mulVec2C L
    simp only [Fin.sum_univ_two, Fin.isValue]
    ring
  have hmul_rhs : ∀ i j : Fin 2,
      cMatMul L Rg i j = a i * starRingEnd ℂ (mulVec2C (adjoint2C Rg) b j) := by
    intro i j
    unfold cMatMul mulVec2C adjoint2C L
    simp only [Fin.sum_univ_two, Fin.isValue, map_add, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    ring
  have hiff : (cMatMul Tf.toMat L = cMatMul L Rg) ↔
      ∃ lam : ℂ, (mulVec2C Tf.toMat a = fun i => lam * a i) ∧
        (mulVec2C (adjoint2C Rg) b = fun j => starRingEnd ℂ lam * b j) := by
    constructor
    · intro hmat
      rcases ha with ⟨i₀, hi₀⟩
      rcases hb with ⟨j₀, hj₀⟩
      let lam : ℂ := starRingEnd ℂ (mulVec2C (adjoint2C Rg) b j₀) / starRingEnd ℂ (b j₀)
      have hconj_b0 : starRingEnd ℂ (b j₀) ≠ 0 := by
        intro hzero
        apply hj₀
        have := congrArg (starRingEnd ℂ) hzero
        simpa using this
      refine ⟨lam, ?_, ?_⟩
      · funext i
        have hij := congrFun (congrFun hmat i) j₀
        rw [hmul_lhs, hmul_rhs] at hij
        have hdiv : mulVec2C Tf.toMat a i =
            (a i * starRingEnd ℂ (mulVec2C (adjoint2C Rg) b j₀)) / starRingEnd ℂ (b j₀) := by
          exact eq_div_of_mul_eq hconj_b0 hij
        rw [hdiv]
        unfold lam
        ring
      · funext j
        have hij := congrFun (congrFun hmat i₀) j
        rw [hmul_lhs, hmul_rhs] at hij
        have hlhs : mulVec2C Tf.toMat a i₀ = lam * a i₀ := by
          have hij0 := congrFun (congrFun hmat i₀) j₀
          rw [hmul_lhs, hmul_rhs] at hij0
          have hdiv : mulVec2C Tf.toMat a i₀ =
              (a i₀ * starRingEnd ℂ (mulVec2C (adjoint2C Rg) b j₀)) / starRingEnd ℂ (b j₀) :=
            eq_div_of_mul_eq hconj_b0 hij0
          rw [hdiv]
          unfold lam
          ring
        rw [hlhs] at hij
        have hconj_eq : starRingEnd ℂ (mulVec2C (adjoint2C Rg) b j) =
            lam * starRingEnd ℂ (b j) := by
          apply mul_left_cancel₀ hi₀
          calc
            a i₀ * starRingEnd ℂ (mulVec2C (adjoint2C Rg) b j) =
                (lam * a i₀) * starRingEnd ℂ (b j) := hij.symm
            _ = a i₀ * (lam * starRingEnd ℂ (b j)) := by ring
        have hstep := congrArg (starRingEnd ℂ) hconj_eq
        simpa only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] using hstep
    · rintro ⟨lam, ha_eig, hb_eig⟩
      ext i j
      rw [hmul_lhs, hmul_rhs, ha_eig, hb_eig]
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
  refine ⟨hiff, ?_⟩
  intro hnilp hmat
  rcases hiff.mp hmat with ⟨lam, ha_eig, hb_eig⟩
  have hlam0 : lam = 0 := by
    rcases hnilp with hqf | hqg
    · rcases ha with ⟨i₀, hi₀⟩
      have hsq := congrFun (traceless_sq_mulVec Tf a) i₀
      have heig2 : mulVec2C Tf.toMat (mulVec2C Tf.toMat a) i₀ = lam ^ 2 * a i₀ := by
        rw [ha_eig]
        unfold mulVec2C
        have h1 := congrFun ha_eig 0
        have h2 := congrFun ha_eig 1
        unfold mulVec2C at h1 h2
        simp only [Fin.isValue] at h1 h2 ⊢
        rcases fin2_eq_zero_or_one i₀ with rfl | rfl
        · linear_combination lam * h1
        · linear_combination lam * h2
      rw [hsq, hqf, zero_mul] at heig2
      have hlam2 : lam ^ 2 = 0 := (mul_eq_zero.mp heig2.symm).resolve_right hi₀
      exact eq_zero_of_pow_eq_zero hlam2
    · rcases hb with ⟨j₀, hj₀⟩
      let RgT : Traceless2C := if s then Tg else Tg.adj
      have hRgT_toMat : RgT.toMat = adjoint2C Rg := by
        cases s
        · simp only [RgT, Rg, Bool.false_eq_true, ite_false, Traceless2C.adj_toMat]
        · simp only [RgT, Rg, ite_true]
          ext i j
          unfold adjoint2C
          simp only [RingHomCompTriple.comp_apply, RingHom.id_apply]
      have hRgT_q : RgT.q = 0 := by
        cases s
        · simp only [RgT, Bool.false_eq_true, ite_false, Traceless2C.adj_q, hqg, map_zero]
        · simp only [RgT, ite_true, hqg]
      have hsq := congrFun (traceless_sq_mulVec RgT b) j₀
      rw [hRgT_toMat] at hsq
      have heig2 : mulVec2C (adjoint2C Rg) (mulVec2C (adjoint2C Rg) b) j₀ =
          (starRingEnd ℂ lam) ^ 2 * b j₀ := by
        rw [hb_eig]
        unfold mulVec2C
        have h1 := congrFun hb_eig 0
        have h2 := congrFun hb_eig 1
        unfold mulVec2C at h1 h2
        simp only [Fin.isValue] at h1 h2 ⊢
        rcases fin2_eq_zero_or_one j₀ with rfl | rfl
        · linear_combination starRingEnd ℂ lam * h1
        · linear_combination starRingEnd ℂ lam * h2
      rw [hsq, hRgT_q, zero_mul] at heig2
      have hclam2 : (starRingEnd ℂ lam) ^ 2 = 0 := (mul_eq_zero.mp heig2.symm).resolve_right hj₀
      have hclam0 : starRingEnd ℂ lam = 0 := eq_zero_of_pow_eq_zero hclam2
      have := congrArg (starRingEnd ℂ) hclam0
      simpa using this
  subst hlam0
  refine ⟨?_, ?_⟩
  · funext i; rw [ha_eig]; dsimp only; rw [zero_mul]
  · funext j; rw [hb_eig]; dsimp only; rw [map_zero, zero_mul]

/-- Pointwise sum of two `Traceless2C` structures. -/
def Traceless2C.add (T₁ T₂ : Traceless2C) : Traceless2C :=
  ⟨T₁.p + T₂.p, T₁.b + T₂.b, T₁.c + T₂.c⟩

/-- Real scalar multiple of a `Traceless2C` structure. -/
def Traceless2C.smul (r : ℝ) (T : Traceless2C) : Traceless2C :=
  ⟨(r : ℂ) * T.p, (r : ℂ) * T.b, (r : ℂ) * T.c⟩

lemma Traceless2C.add_toMat (T₁ T₂ : Traceless2C) (i j : Fin 2) :
    (Traceless2C.add T₁ T₂).toMat i j = T₁.toMat i j + T₂.toMat i j := by
  unfold Traceless2C.add Traceless2C.toMat mat2C
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one j with rfl | rfl <;>
    first | rfl | (dsimp only; ring)

lemma Traceless2C.smul_toMat (r : ℝ) (T : Traceless2C) (i j : Fin 2) :
    (Traceless2C.smul r T).toMat i j = (r : ℂ) * T.toMat i j := by
  unfold Traceless2C.smul Traceless2C.toMat mat2C
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one j with rfl | rfl <;>
    first | rfl | (dsimp only; ring)

lemma Traceless2C.real6_roundtrip (T : Traceless2C) :
    real6ToTraceless (tracelessToReal6 T) = T := by
  cases T with
  | mk p b c =>
    unfold real6ToTraceless tracelessToReal6
    congr 1

/-- Real Frobenius inner product of two 2x2 complex matrices. -/
def frobInner2C (A B : Fin 2 → Fin 2 → ℂ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, (starRingEnd ℂ (A i j) * B i j).re

/-- Real Frobenius inner product of two 4th-order complex tensors. -/
def frobInner4 (A B : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) : ℝ :=
  ∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ p₁ : Fin 2, ∑ p₂ : Fin 2,
    (starRingEnd ℂ (A i₁ i₂ p₁ p₂) * B i₁ i₂ p₁ p₂).re

lemma conj_mul_re_self (z : ℂ) : (starRingEnd ℂ z * z).re = Complex.normSq z := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

lemma conj_mul_re_symm (z w : ℂ) :
    (starRingEnd ℂ z * w).re = (starRingEnd ℂ w * z).re := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma frobInner2C_self (A : Fin 2 → Fin 2 → ℂ) : frobInner2C A A = frobSq2C A := by
  unfold frobInner2C frobSq2C
  simp only [Fin.sum_univ_two, Fin.isValue, conj_mul_re_self]
  ring

lemma frobInner4_self (A : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    frobInner4 A A = frobSq4 A := by
  unfold frobInner4 frobSq4
  apply Finset.sum_congr rfl; intro i₁ _
  apply Finset.sum_congr rfl; intro i₂ _
  apply Finset.sum_congr rfl; intro p₁ _
  apply Finset.sum_congr rfl; intro p₂ _
  exact conj_mul_re_self (A i₁ i₂ p₁ p₂)

/-- Active-slot residual operator at a 2nd-order edge `k` and 4th-order pair `(k, j₁, j₂)`. -/
def edgeDiff2C {n m₂ m₄ : ℕ} (X : WhitenedList n m₂ m₄) (k : Fin m₂)
    (T : Fin n → Traceless2C) : Fin 2 → Fin 2 → ℂ :=
  fun i j => cMatMul (T (X.b2 k).fPos).toMat (X.b2 k).val i j -
    cMatMul (X.b2 k).val (adjoint2C (T (X.b2 k).fNeg).toMat) i j

/-- Active-slot residual operator at a 4th-order block pair `(k, j₁, j₂)`. -/
def blockDiff4 {n m₂ m₄ : ℕ} (X : WhitenedList n m₂ m₄) (k : Fin m₄) (j₁ j₂ : Fin 4)
    (T : Fin n → Traceless2C) : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ :=
  fun i₁ i₂ p₁ p₂ =>
    actBlock4Slot j₁ (T ((X.b4 k).slotVertex j₁)).toMat (X.b4 k).val i₁ i₂ p₁ p₂ -
    actBlock4Slot j₂ (T ((X.b4 k).slotVertex j₂)).toMat (X.b4 k).val i₁ i₂ p₁ p₂

/-- Symmetrized active-slot Gram bilinear form `G_S(T₁, T₂)` on `Fin n → Traceless2C`. -/
def gramBilin {n m₂ m₄ : ℕ} (S : Fin n → Prop) [DecidablePred S]
    (X : WhitenedList n m₂ m₄) (T₁ T₂ : Fin n → Traceless2C) : ℝ :=
  (∑ k : Fin m₂, if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then
    frobInner2C (edgeDiff2C X k T₁) (edgeDiff2C X k T₂) else 0) +
  (∑ k : Fin m₄, ∑ j₁ : Fin 4, ∑ j₂ : Fin 4,
    if j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂) then
      frobInner4 (blockDiff4 X k j₁ j₂ T₁) (blockDiff4 X k j₁ j₂ T₂)
    else 0)

/-- Gram bilinear form of all active constraints in `S` dropped when shrinking to `S'`. -/
def droppedGram {n m₂ m₄ : ℕ} (S S' : Fin n → Prop) [DecidablePred S] [DecidablePred S']
    (X : WhitenedList n m₂ m₄) (T₁ T₂ : Fin n → Traceless2C) : ℝ :=
  (∑ k : Fin m₂, if (S (X.b2 k).fPos ∧ S (X.b2 k).fNeg) ∧
      ¬ (S' (X.b2 k).fPos ∧ S' (X.b2 k).fNeg) then
    frobInner2C (edgeDiff2C X k T₁) (edgeDiff2C X k T₂) else 0) +
  (∑ k : Fin m₄, ∑ j₁ : Fin 4, ∑ j₂ : Fin 4,
    if (j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂)) ∧
      ¬ (j₁ < j₂ ∧ S' ((X.b4 k).slotVertex j₁) ∧ S' ((X.b4 k).slotVertex j₂)) then
      frobInner4 (blockDiff4 X k j₁ j₂ T₁) (blockDiff4 X k j₁ j₂ T₂)
    else 0)

lemma edgeDiff2C_add {n m₂ m₄ : ℕ} (X : WhitenedList n m₂ m₄) (k : Fin m₂)
    (T₁ T₂ : Fin n → Traceless2C) (i j : Fin 2) :
    edgeDiff2C X k (fun f => Traceless2C.add (T₁ f) (T₂ f)) i j =
      edgeDiff2C X k T₁ i j + edgeDiff2C X k T₂ i j := by
  unfold edgeDiff2C cMatMul adjoint2C
  simp only [Traceless2C.add_toMat, map_add, Fin.sum_univ_two, Fin.isValue]
  ring

lemma edgeDiff2C_smul {n m₂ m₄ : ℕ} (X : WhitenedList n m₂ m₄) (k : Fin m₂)
    (r : ℝ) (T : Fin n → Traceless2C) (i j : Fin 2) :
    edgeDiff2C X k (fun f => Traceless2C.smul r (T f)) i j =
      (r : ℂ) * edgeDiff2C X k T i j := by
  unfold edgeDiff2C cMatMul adjoint2C
  simp only [Traceless2C.smul_toMat, map_mul, Complex.conj_ofReal, Fin.sum_univ_two, Fin.isValue]
  ring

lemma blockDiff4_add {n m₂ m₄ : ℕ} (X : WhitenedList n m₂ m₄) (k : Fin m₄) (j₁ j₂ : Fin 4)
    (T₁ T₂ : Fin n → Traceless2C) (i₁ i₂ p₁ p₂ : Fin 2) :
    blockDiff4 X k j₁ j₂ (fun f => Traceless2C.add (T₁ f) (T₂ f)) i₁ i₂ p₁ p₂ =
      blockDiff4 X k j₁ j₂ T₁ i₁ i₂ p₁ p₂ + blockDiff4 X k j₁ j₂ T₂ i₁ i₂ p₁ p₂ := by
  unfold blockDiff4 actBlock4Slot
  have hact : ∀ (j : Fin 4) (A B : Traceless2C),
      actBlock4Slot j (Traceless2C.add A B).toMat (X.b4 k).val i₁ i₂ p₁ p₂ =
      actBlock4Slot j A.toMat (X.b4 k).val i₁ i₂ p₁ p₂ +
        actBlock4Slot j B.toMat (X.b4 k).val i₁ i₂ p₁ p₂ := fun j A B => by
    rcases j with ⟨_ | _ | _ | _ | r, hr⟩
    · unfold actBlock4Slot actLeg1
      simp only [Traceless2C.add_toMat, Fin.sum_univ_two, Fin.isValue]; ring
    · unfold actBlock4Slot actLeg2
      simp only [Traceless2C.add_toMat, Fin.sum_univ_two, Fin.isValue]; ring
    · unfold actBlock4Slot actLeg3Conj
      simp only [Traceless2C.add_toMat, map_add, Fin.sum_univ_two, Fin.isValue]; ring
    · unfold actBlock4Slot actLeg4Conj
      simp only [Traceless2C.add_toMat, map_add, Fin.sum_univ_two, Fin.isValue]; ring
    · omega
  unfold actBlock4Slot at hact
  rw [hact j₁, hact j₂]
  ring

lemma blockDiff4_smul {n m₂ m₄ : ℕ} (X : WhitenedList n m₂ m₄) (k : Fin m₄) (j₁ j₂ : Fin 4)
    (r : ℝ) (T : Fin n → Traceless2C) (i₁ i₂ p₁ p₂ : Fin 2) :
    blockDiff4 X k j₁ j₂ (fun f => Traceless2C.smul r (T f)) i₁ i₂ p₁ p₂ =
      (r : ℂ) * blockDiff4 X k j₁ j₂ T i₁ i₂ p₁ p₂ := by
  unfold blockDiff4 actBlock4Slot
  have hact : ∀ (j : Fin 4) (A : Traceless2C),
      actBlock4Slot j (Traceless2C.smul r A).toMat (X.b4 k).val i₁ i₂ p₁ p₂ =
      (r : ℂ) * actBlock4Slot j A.toMat (X.b4 k).val i₁ i₂ p₁ p₂ := fun j A => by
    rcases j with ⟨_ | _ | _ | _ | r0, hr⟩
    · unfold actBlock4Slot actLeg1
      simp only [Traceless2C.smul_toMat, Fin.sum_univ_two, Fin.isValue]; ring
    · unfold actBlock4Slot actLeg2
      simp only [Traceless2C.smul_toMat, Fin.sum_univ_two, Fin.isValue]; ring
    · unfold actBlock4Slot actLeg3Conj
      simp only [Traceless2C.smul_toMat, map_mul, Complex.conj_ofReal, Fin.sum_univ_two,
        Fin.isValue]
      ring
    · unfold actBlock4Slot actLeg4Conj
      simp only [Traceless2C.smul_toMat, map_mul, Complex.conj_ofReal, Fin.sum_univ_two,
        Fin.isValue]
      ring
    · omega
  unfold actBlock4Slot at hact
  rw [hact j₁, hact j₂]
  ring

/-- **Claim I16 (6n×6n Gram Kernel Equivalence & Incremental Subtraction)**:
The active-slot Gram bilinear form `G_S(T₁, T₂)` satisfies:
1. Quadratic identity `G_S(T, T) = activeResidualSq S X T ≥ 0`, symmetry, and `ℝ`-bilinearity.
2. Exact kernel equivalence on `Fin n → Traceless2C` and on `ℝ^{6n}` coordinates:
   `InKerA S X T ↔ ∀ U, gramBilin S X T U = 0`.
3. Incremental update: for `S' ⊆ S`, `gramBilin S' X = gramBilin S X - droppedGram S S' X`
   (`G_rem = G_tot - G_dep`, `[Full General]`). -/
theorem i16_gram_kernel_eq {n m₂ m₄ : ℕ} (S : Fin n → Prop) [DecidablePred S]
    (X : WhitenedList n m₂ m₄) :
    (∀ T, gramBilin S X T T = activeResidualSq S X T) ∧
    (∀ T₁ T₂, gramBilin S X T₁ T₂ = gramBilin S X T₂ T₁) ∧
    (∀ T₁ T₂ U, gramBilin S X (fun f => Traceless2C.add (T₁ f) (T₂ f)) U =
      gramBilin S X T₁ U + gramBilin S X T₂ U) ∧
    (∀ r T U, gramBilin S X (fun f => Traceless2C.smul r (T f)) U = r * gramBilin S X T U) ∧
    (∀ T, InKerA S X T ↔ ∀ U, gramBilin S X T U = 0) ∧
    (∀ v : Fin n → Fin 6 → ℝ,
      InKerA S X (fun f => real6ToTraceless (v f)) ↔
        ∀ w : Fin n → Fin 6 → ℝ,
          gramBilin S X (fun f => real6ToTraceless (v f)) (fun f => real6ToTraceless (w f)) = 0) ∧
    (∀ (S' : Fin n → Prop) [DecidablePred S'], (∀ f, S' f → S f) →
      ∀ T₁ T₂, gramBilin S' X T₁ T₂ = gramBilin S X T₁ T₂ - droppedGram S S' X T₁ T₂) := by
  have hdiag : ∀ T, gramBilin S X T T = activeResidualSq S X T := by
    intro T
    unfold gramBilin activeResidualSq
    refine congrArg₂ (· + ·) ?_ ?_
    · apply Finset.sum_congr rfl; intro k _
      by_cases hk : S (X.b2 k).fPos ∧ S (X.b2 k).fNeg
      · simp only [hk, and_self, ite_true]
        exact frobInner2C_self _
      · simp only [hk, ite_false]
    · apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro j₁ _
      apply Finset.sum_congr rfl; intro j₂ _
      by_cases hk : j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂)
      · simp only [hk, and_self, ite_true]
        exact frobInner4_self _
      · simp only [hk, ite_false]
  have hsymm : ∀ T₁ T₂, gramBilin S X T₁ T₂ = gramBilin S X T₂ T₁ := by
    intro T₁ T₂
    unfold gramBilin
    refine congrArg₂ (· + ·) ?_ ?_
    · apply Finset.sum_congr rfl; intro k _
      by_cases hk : S (X.b2 k).fPos ∧ S (X.b2 k).fNeg
      · simp only [hk, and_self, ite_true]
        unfold frobInner2C
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        exact conj_mul_re_symm _ _
      · simp only [hk, ite_false]
    · apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro j₁ _
      apply Finset.sum_congr rfl; intro j₂ _
      by_cases hk : j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂)
      · simp only [hk, and_self, ite_true]
        unfold frobInner4
        apply Finset.sum_congr rfl; intro i₁ _
        apply Finset.sum_congr rfl; intro i₂ _
        apply Finset.sum_congr rfl; intro p₁ _
        apply Finset.sum_congr rfl; intro p₂ _
        exact conj_mul_re_symm _ _
      · simp only [hk, ite_false]
  have hadd : ∀ T₁ T₂ U, gramBilin S X (fun f => Traceless2C.add (T₁ f) (T₂ f)) U =
      gramBilin S X T₁ U + gramBilin S X T₂ U := by
    intro T₁ T₂ U
    unfold gramBilin
    have h2 : (∑ k : Fin m₂, if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then
        frobInner2C (edgeDiff2C X k (fun f => Traceless2C.add (T₁ f) (T₂ f)))
          (edgeDiff2C X k U) else 0) =
        (∑ k : Fin m₂, if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then
          frobInner2C (edgeDiff2C X k T₁) (edgeDiff2C X k U) else 0) +
        (∑ k : Fin m₂, if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then
          frobInner2C (edgeDiff2C X k T₂) (edgeDiff2C X k U) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _
      by_cases hk : S (X.b2 k).fPos ∧ S (X.b2 k).fNeg
      · simp only [hk, and_self, ite_true]
        unfold frobInner2C
        simp_rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        rw [edgeDiff2C_add, map_add, add_mul, Complex.add_re]
      · simp only [hk, ite_false, add_zero]
    have h4 : (∑ k : Fin m₄, ∑ j₁ : Fin 4, ∑ j₂ : Fin 4,
        if j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂) then
          frobInner4 (blockDiff4 X k j₁ j₂ (fun f => Traceless2C.add (T₁ f) (T₂ f)))
            (blockDiff4 X k j₁ j₂ U) else 0) =
        (∑ k : Fin m₄, ∑ j₁ : Fin 4, ∑ j₂ : Fin 4,
          if j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂) then
            frobInner4 (blockDiff4 X k j₁ j₂ T₁) (blockDiff4 X k j₁ j₂ U) else 0) +
        (∑ k : Fin m₄, ∑ j₁ : Fin 4, ∑ j₂ : Fin 4,
          if j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂) then
            frobInner4 (blockDiff4 X k j₁ j₂ T₂) (blockDiff4 X k j₁ j₂ U) else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro j₁ _
      apply Finset.sum_congr rfl; intro j₂ _
      by_cases hk : j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂)
      · simp only [hk, and_self, ite_true]
        unfold frobInner4
        simp_rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i₁ _
        apply Finset.sum_congr rfl; intro i₂ _
        apply Finset.sum_congr rfl; intro p₁ _
        apply Finset.sum_congr rfl; intro p₂ _
        rw [blockDiff4_add, map_add, add_mul, Complex.add_re]
      · simp only [hk, ite_false, add_zero]
    rw [h2, h4]; ring
  have hsmul : ∀ r T U, gramBilin S X (fun f => Traceless2C.smul r (T f)) U =
      r * gramBilin S X T U := by
    intro r T U
    unfold gramBilin
    have h2 : (∑ k : Fin m₂, if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then
        frobInner2C (edgeDiff2C X k (fun f => Traceless2C.smul r (T f)))
          (edgeDiff2C X k U) else 0) =
        r * (∑ k : Fin m₂, if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then
          frobInner2C (edgeDiff2C X k T) (edgeDiff2C X k U) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      by_cases hk : S (X.b2 k).fPos ∧ S (X.b2 k).fNeg
      · simp only [hk, and_self, ite_true]
        unfold frobInner2C
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        rw [edgeDiff2C_smul, map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]
      · simp only [hk, ite_false, mul_zero]
    have h4 : (∑ k : Fin m₄, ∑ j₁ : Fin 4, ∑ j₂ : Fin 4,
        if j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂) then
          frobInner4 (blockDiff4 X k j₁ j₂ (fun f => Traceless2C.smul r (T f)))
            (blockDiff4 X k j₁ j₂ U) else 0) =
        r * (∑ k : Fin m₄, ∑ j₁ : Fin 4, ∑ j₂ : Fin 4,
          if j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂) then
            frobInner4 (blockDiff4 X k j₁ j₂ T) (blockDiff4 X k j₁ j₂ U) else 0) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro j₁ _
      apply Finset.sum_congr rfl; intro j₂ _
      by_cases hk : j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂)
      · simp only [hk, and_self, ite_true]
        unfold frobInner4
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i₁ _
        apply Finset.sum_congr rfl; intro i₂ _
        apply Finset.sum_congr rfl; intro p₁ _
        apply Finset.sum_congr rfl; intro p₂ _
        rw [blockDiff4_smul, map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]
      · simp only [hk, ite_false, mul_zero]
    rw [h2, h4]; ring
  have hker_iff : ∀ T, InKerA S X T ↔ ∀ U, gramBilin S X T U = 0 := by
    intro T
    constructor
    · intro hker U
      unfold gramBilin
      have h2 : (∑ k : Fin m₂, if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then
          frobInner2C (edgeDiff2C X k T) (edgeDiff2C X k U) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        by_cases hk : S (X.b2 k).fPos ∧ S (X.b2 k).fNeg
        · simp only [hk, and_self, ite_true]
          unfold frobInner2C edgeDiff2C
          apply Finset.sum_eq_zero; intro i _
          apply Finset.sum_eq_zero; intro j _
          have heq := congrFun (congrFun (hker.1 k hk.1 hk.2) i) j
          rw [heq, sub_self, map_zero, zero_mul, Complex.zero_re]
        · simp only [hk, ite_false]
      have h4 : (∑ k : Fin m₄, ∑ j₁ : Fin 4, ∑ j₂ : Fin 4,
          if j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂) then
            frobInner4 (blockDiff4 X k j₁ j₂ T) (blockDiff4 X k j₁ j₂ U) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        apply Finset.sum_eq_zero; intro j₁ _
        apply Finset.sum_eq_zero; intro j₂ _
        by_cases hk : j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂)
        · simp only [hk, and_self, ite_true]
          unfold frobInner4 blockDiff4
          apply Finset.sum_eq_zero; intro i₁ _
          apply Finset.sum_eq_zero; intro i₂ _
          apply Finset.sum_eq_zero; intro p₁ _
          apply Finset.sum_eq_zero; intro p₂ _
          have heq := congrFun (congrFun (congrFun (congrFun
            (hker.2 k j₁ j₂ hk.1 hk.2.1 hk.2.2) i₁) i₂) p₁) p₂
          rw [heq, sub_self, map_zero, zero_mul, Complex.zero_re]
        · simp only [hk, ite_false]
      rw [h2, h4, add_zero]
    · intro hzero
      have hact0 : activeResidualSq S X T = 0 := by
        rw [← hdiag T]
        exact hzero T
      exact (activeResidualSq_eq_zero_iff S X T).mp hact0
  have hreal6 : ∀ v : Fin n → Fin 6 → ℝ,
      InKerA S X (fun f => real6ToTraceless (v f)) ↔
        ∀ w : Fin n → Fin 6 → ℝ,
          gramBilin S X (fun f => real6ToTraceless (v f))
            (fun f => real6ToTraceless (w f)) = 0 := by
    intro v
    rw [hker_iff]
    constructor
    · intro h U; exact h _
    · intro h U
      have hrt : (fun f => real6ToTraceless (tracelessToReal6 (U f))) = U := by
        funext f; exact Traceless2C.real6_roundtrip (U f)
      simpa only [hrt] using h (fun f => tracelessToReal6 (U f))
  have hsub : ∀ (S' : Fin n → Prop) [DecidablePred S'], (∀ f, S' f → S f) →
      ∀ T₁ T₂, gramBilin S' X T₁ T₂ = gramBilin S X T₁ T₂ - droppedGram S S' X T₁ T₂ := by
    intro S' _ hsub_mem T₁ T₂
    have hsplit : gramBilin S X T₁ T₂ =
        gramBilin S' X T₁ T₂ + droppedGram S S' X T₁ T₂ := by
      unfold gramBilin droppedGram
      have h2 : (∑ k : Fin m₂, if S (X.b2 k).fPos ∧ S (X.b2 k).fNeg then
          frobInner2C (edgeDiff2C X k T₁) (edgeDiff2C X k T₂) else 0) =
          (∑ k : Fin m₂, if S' (X.b2 k).fPos ∧ S' (X.b2 k).fNeg then
            frobInner2C (edgeDiff2C X k T₁) (edgeDiff2C X k T₂) else 0) +
          (∑ k : Fin m₂, if (S (X.b2 k).fPos ∧ S (X.b2 k).fNeg) ∧
              ¬ (S' (X.b2 k).fPos ∧ S' (X.b2 k).fNeg) then
            frobInner2C (edgeDiff2C X k T₁) (edgeDiff2C X k T₂) else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro k _
        by_cases hs : S (X.b2 k).fPos ∧ S (X.b2 k).fNeg
        · by_cases hs' : S' (X.b2 k).fPos ∧ S' (X.b2 k).fNeg
          · simp only [hs, hs', and_self, not_true_eq_false, and_false, ite_true, ite_false,
              add_zero]
          · simp only [eq_true hs, eq_false hs', not_false_eq_true, and_self, ite_true,
              ite_false, zero_add]
        · have hs' : ¬ (S' (X.b2 k).fPos ∧ S' (X.b2 k).fNeg) :=
            fun h => hs ⟨hsub_mem _ h.1, hsub_mem _ h.2⟩
          simp only [hs, hs', false_and, ite_false, add_zero]
      have h4 : (∑ k : Fin m₄, ∑ j₁ : Fin 4, ∑ j₂ : Fin 4,
          if j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂) then
            frobInner4 (blockDiff4 X k j₁ j₂ T₁) (blockDiff4 X k j₁ j₂ T₂) else 0) =
          (∑ k : Fin m₄, ∑ j₁ : Fin 4, ∑ j₂ : Fin 4,
            if j₁ < j₂ ∧ S' ((X.b4 k).slotVertex j₁) ∧ S' ((X.b4 k).slotVertex j₂) then
              frobInner4 (blockDiff4 X k j₁ j₂ T₁) (blockDiff4 X k j₁ j₂ T₂) else 0) +
          (∑ k : Fin m₄, ∑ j₁ : Fin 4, ∑ j₂ : Fin 4,
            if (j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂)) ∧
                ¬ (j₁ < j₂ ∧ S' ((X.b4 k).slotVertex j₁) ∧ S' ((X.b4 k).slotVertex j₂)) then
              frobInner4 (blockDiff4 X k j₁ j₂ T₁) (blockDiff4 X k j₁ j₂ T₂) else 0) := by
        simp_rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro j₁ _
        apply Finset.sum_congr rfl; intro j₂ _
        by_cases hs : j₁ < j₂ ∧ S ((X.b4 k).slotVertex j₁) ∧ S ((X.b4 k).slotVertex j₂)
        · by_cases hs' : j₁ < j₂ ∧ S' ((X.b4 k).slotVertex j₁) ∧ S' ((X.b4 k).slotVertex j₂)
          · simp only [hs, hs', and_self, not_true_eq_false, and_false, ite_true, ite_false,
              add_zero]
          · simp only [eq_true hs, eq_false hs', not_false_eq_true, and_self, ite_true,
              ite_false, zero_add]
        · have hs' : ¬ (j₁ < j₂ ∧ S' ((X.b4 k).slotVertex j₁) ∧ S' ((X.b4 k).slotVertex j₂)) :=
            fun h => hs ⟨h.1, hsub_mem _ h.2.1, hsub_mem _ h.2.2⟩
          simp only [hs, hs', false_and, ite_false, add_zero]
      rw [h2, h4]; ring
    linarith
  exact ⟨hdiag, hsymm, hadd, hsmul, hker_iff, hreal6, hsub⟩

/-- Number of active vertices in a boolean vertex mask `S : Fin n → Bool`. -/
def activeCount {n : ℕ} (S : Fin n → Bool) : ℕ :=
  ∑ f : Fin n, if S f then 1 else 0

/-- **Claim I16 (Hereditary Normalizability, Simultaneous Peeling Soundness & Finite Termination)**:
1. Every kernel tuple (`InKerA`), compatible normalized tuple (`IsCompatibleS`), and nilpotent
   tuple (`IsNilpotentS`) restricts monotonically to any subset `S' ⊆ S`.
2. Consequently, simultaneous peeling of any batch of vertices `S_fail` is unconditionally sound:
   if the peeled subset `S \ S_fail` is unnormalizable, then `S` itself is unnormalizable.
3. Any monotone vertex-shrinking peeling step operator `step : (Fin n → Bool) → (Fin n → Bool)`
   reaches a fixed point `step (step^[n] S₀) = step^[n] S₀` within `n` rounds (`[Full General]`). -/
theorem i16_normalizable_hereditary {n m₂ m₄ : ℕ} (X : WhitenedList n m₂ m₄) :
    (∀ (S S' : Fin n → Prop), (∀ f, S' f → S f) → ∀ T,
      (InKerA S X T → InKerA S' X T) ∧
      (IsCompatibleS S X T → IsCompatibleS S' X T) ∧
      (IsNilpotentS S X T → IsNilpotentS S' X T)) ∧
    (∀ (S S_fail : Fin n → Prop),
      (¬ ∃ T, IsCompatibleS (fun f => S f ∧ ¬ S_fail f) X T) →
      ¬ ∃ T, IsCompatibleS S X T) ∧
    (∀ (step : (Fin n → Bool) → (Fin n → Bool)),
      (∀ S f, step S f = true → S f = true) →
      let S_fin := step^[n] (fun _ => true)
      step S_fin = S_fin) := by
  have hmono : ∀ (S S' : Fin n → Prop), (∀ f, S' f → S f) → ∀ T,
      (InKerA S X T → InKerA S' X T) ∧
      (IsCompatibleS S X T → IsCompatibleS S' X T) ∧
      (IsNilpotentS S X T → IsNilpotentS S' X T) := by
    intro S S' hsub T
    have hker : InKerA S X T → InKerA S' X T := fun hk =>
      ⟨fun k h1 h2 => hk.1 k (hsub _ h1) (hsub _ h2),
       fun k j₁ j₂ hj h1 h2 => hk.2 k j₁ j₂ hj (hsub _ h1) (hsub _ h2)⟩
    refine ⟨hker, ?_, ?_⟩
    · intro ⟨hk, hq⟩; exact ⟨hker hk, fun f hf => hq f (hsub f hf)⟩
    · intro ⟨hk, hq⟩; exact ⟨hker hk, fun f hf => hq f (hsub f hf)⟩
  refine ⟨hmono, ?_, ?_⟩
  · intro S S_fail hno ⟨T, hcomp⟩
    exact hno ⟨T, (hmono S (fun f => S f ∧ ¬ S_fail f) (fun _ hf => hf.1) T).2.1 hcomp⟩
  · intro step hshrink
    let S₀ : Fin n → Bool := fun _ => true
    have hdrop : ∀ S : Fin n → Bool, step S ≠ S → activeCount (step S) < activeCount S := by
      intro S hne
      have hex : ∃ f₀ : Fin n, S f₀ = true ∧ step S f₀ = false := by
        by_contra hnone
        apply hne
        funext f
        by_cases hsf : S f = true
        · cases hst : step S f
          · exfalso; exact hnone ⟨f, hsf, hst⟩
          · exact hsf.symm
        · have hsf_false : S f = false := Bool.eq_false_iff.mpr hsf
          cases hst : step S f
          · exact hsf_false.symm
          · exfalso; exact hsf (hshrink S f hst)
      rcases hex with ⟨f₀, hsf₀, hst₀⟩
      unfold activeCount
      apply Finset.sum_lt_sum
      · intro f _
        by_cases hst : step S f = true
        · have hsf : S f = true := hshrink S f hst
          simp only [hst, hsf, ite_true, le_refl]
        · have hst_f : step S f = false := Bool.eq_false_iff.mpr hst
          simp only [hst_f, Bool.false_eq_true, ite_false]
          by_cases hsf : S f = true
          · simp only [hsf, ite_true]; omega
          · have hsf_f : S f = false := Bool.eq_false_iff.mpr hsf
            simp only [hsf_f, Bool.false_eq_true, ite_false, le_refl]
      · refine ⟨f₀, Finset.mem_univ f₀, ?_⟩
        simp only [hsf₀, hst₀, Bool.false_eq_true, ite_true, ite_false]
        omega
    have hS0_cnt : activeCount S₀ = n := by
      unfold activeCount S₀
      simp only [ite_true, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
    have hinv : ∀ k : ℕ, step (step^[k] S₀) = step^[k] S₀ ∨
        activeCount (step^[k] S₀) + k ≤ n := by
      intro k
      induction k with
      | zero => right; rw [Function.iterate_zero_apply, hS0_cnt]; omega
      | succ k ih =>
        rcases ih with hfix | hbd
        · left
          rw [Function.iterate_succ_apply', hfix, hfix]
        · by_cases heq : step (step^[k] S₀) = step^[k] S₀
          · left
            rw [Function.iterate_succ_apply', heq, heq]
          · right
            have hlt := hdrop (step^[k] S₀) heq
            rw [Function.iterate_succ_apply']
            omega
    rcases hinv n with hfix | hbd
    · exact hfix
    · have hcnt0 : activeCount (step^[n] S₀) = 0 := by omega
      have hall_false : ∀ f : Fin n, (step^[n] S₀) f = false := by
        intro f
        by_contra htf
        have htrue : (step^[n] S₀) f = true := Bool.eq_true_of_not_eq_false htf
        have hle := Finset.single_le_sum (f := fun g : Fin n => if (step^[n] S₀) g then 1 else 0)
          (fun g _ => by by_cases hg : (step^[n] S₀) g = true <;> simp [hg]) (Finset.mem_univ f)
        have hite : (if (step^[n] S₀) f then 1 else 0) = 1 := by simp [htrue]
        rw [hite] at hle
        change 1 ≤ activeCount (step^[n] S₀) at hle
        omega
      funext f
      have hf_false : (step^[n] S₀) f = false := hall_false f
      cases hst : step (step^[n] S₀) f
      · exact hf_false.symm
      · exfalso
        have htrue : (step^[n] S₀) f = true := hshrink _ f hst
        rw [hf_false] at htrue
        exact Bool.false_ne_true htrue

/-- Monotone binary search over `[lo, hi]` returning the first `l` satisfying `P l`. -/
def peelBSearch (P : ℕ → Prop) [DecidablePred P] (lo hi : ℕ) : ℕ :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    if P mid then peelBSearch P lo mid else peelBSearch P (mid + 1) hi
  else lo
termination_by hi - lo
decreasing_by
  · exact Nat.sub_lt_sub_right (by omega) (by omega)
  · exact Nat.sub_lt_sub_left h (by omega)

/-- Exact number of oracle evaluations performed by `peelBSearch`. -/
def peelBSearchSteps (P : ℕ → Prop) [DecidablePred P] (lo hi : ℕ) : ℕ :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    1 + (if P mid then peelBSearchSteps P lo mid else peelBSearchSteps P (mid + 1) hi)
  else 0
termination_by hi - lo
decreasing_by
  · exact Nat.sub_lt_sub_right (by omega) (by omega)
  · exact Nat.sub_lt_sub_left h (by omega)

/-- Peeling tree realized at round `l` depending on whether failing components enter a
half-integer 4th-order self-loop (`isHalfTail = true`, `ν = l - 1/2`) or terminate as an
integer layer (`isHalfTail = false`, `ν = l`). -/
def peelRoundTree (l : ℕ) (isHalfTail : Bool) : PeelTree :=
  if isHalfTail then PeelTree.step^[l - 1] PeelTree.empty
  else PeelTree.step^[l] PeelTree.term

lemma peelTree_step_iterate_nu (d : ℕ) (t : PeelTree) :
    (PeelTree.step^[d] t).nu = (d : ℝ) + t.nu := by
  have hstep : ∀ x : PeelTree, (PeelTree.step x).nu = 1 + x.nu := fun _ => rfl
  induction d with
  | zero => rw [Function.iterate_zero_apply, Nat.cast_zero, zero_add]
  | succ d ih =>
    rw [Function.iterate_succ_apply', hstep, ih]
    push_cast; ring

/-- **Claim I16 (Equation 79, Binary Search Correctness, Log Bound & Sharp Exponent Formula)**:
1. For any monotone predicate `P : ℕ → Prop` on `[lo, hi]` with `P hi`, `peelBSearch P lo hi`
   returns the exact minimum `l ∈ [lo, hi]` such that `P l` holds, in at most `k` queries
   whenever `hi - lo + 1 ≤ 2 ^ k` (`O(log(2F))` arithmetic closure tests).
2. Equation (79) exponent formula: at critical round `l ≥ 1`, `peelRoundTree l true` gives
   `ν = l - 1/2` while `peelRoundTree l false` gives `ν = l`, interlacing all positive
   half-integers strictly (`(l : ℝ) - 1/2 < (l : ℝ) < (l : ℝ) + 1/2`) (`[Full General]`). -/
theorem i16_binary_search_exponent_formula (P : ℕ → Prop) [DecidablePred P]
    (hmono : ∀ a b : ℕ, a ≤ b → P a → P b) :
    (∀ lo hi : ℕ, lo ≤ hi → P hi →
      let l := peelBSearch P lo hi
      lo ≤ l ∧ l ≤ hi ∧ P l ∧ (∀ x : ℕ, lo ≤ x → P x → l ≤ x)) ∧
    (∀ k lo hi : ℕ, hi - lo + 1 ≤ 2 ^ k → peelBSearchSteps P lo hi ≤ k) ∧
    (∀ l : ℕ, 1 ≤ l →
      (peelRoundTree l true).nu = (l : ℝ) - 1 / 2 ∧
      (peelRoundTree l false).nu = (l : ℝ) ∧
      (peelRoundTree l true).nu < (peelRoundTree l false).nu ∧
      (peelRoundTree l false).nu < (peelRoundTree (l + 1) true).nu) := by
  have hbsearch : ∀ d lo hi : ℕ, hi - lo = d → lo ≤ hi → P hi →
      lo ≤ peelBSearch P lo hi ∧ peelBSearch P lo hi ≤ hi ∧ P (peelBSearch P lo hi) ∧
        (∀ x : ℕ, lo ≤ x → P x → peelBSearch P lo hi ≤ x) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro lo hi hd hle hPhi
      by_cases hlt : lo < hi
      · let mid : ℕ := (lo + hi) / 2
        have hmid_ge : lo ≤ mid := by unfold mid; omega
        have hmid_lt : mid < hi := by unfold mid; omega
        by_cases hpm : P mid
        · have hbs : peelBSearch P lo hi = peelBSearch P lo mid := by
            conv_lhs => rw [peelBSearch]
            simp [hlt, hpm, mid]
          rw [hbs]
          have hd_lt : mid - lo < d := by rw [← hd]; omega
          have hsub := ih (mid - lo) hd_lt lo mid rfl hmid_ge hpm
          exact ⟨hsub.1, hsub.2.1.trans hmid_lt.le, hsub.2.2.1, hsub.2.2.2⟩
        · have hbs : peelBSearch P lo hi = peelBSearch P (mid + 1) hi := by
            conv_lhs => rw [peelBSearch]
            simp [hlt, hpm, mid]
          rw [hbs]
          have hd_lt : hi - (mid + 1) < d := by rw [← hd]; omega
          have hsub := ih (hi - (mid + 1)) hd_lt (mid + 1) hi rfl hmid_lt hPhi
          refine ⟨hmid_ge.trans ((Nat.le_succ _).trans hsub.1), hsub.2.1, hsub.2.2.1, ?_⟩
          intro x hxlo hPx
          by_cases hx_le : x ≤ mid
          · exfalso; exact hpm (hmono x mid hx_le hPx)
          · exact hsub.2.2.2 x (by omega) hPx
      · have heq : lo = hi := by omega
        subst heq
        have hbs : peelBSearch P lo lo = lo := by
          conv_lhs => rw [peelBSearch]
          simp
        rw [hbs]
        exact ⟨le_refl _, le_refl _, hPhi, fun _ hx _ => hx⟩
  have hsteps : ∀ k lo hi : ℕ, hi - lo + 1 ≤ 2 ^ k → peelBSearchSteps P lo hi ≤ k := by
    intro k
    induction k with
    | zero =>
      intro lo hi hle
      have hnot : ¬ (lo < hi) := by simp only [pow_zero] at hle; omega
      have hbs : peelBSearchSteps P lo hi = 0 := by
        conv_lhs => rw [peelBSearchSteps]
        simp [hnot]
      rw [hbs]
    | succ k ih =>
      intro lo hi hle
      by_cases hlt : lo < hi
      · let mid : ℕ := (lo + hi) / 2
        have hpow_eq : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        by_cases hpm : P mid
        · have hbs : peelBSearchSteps P lo hi = 1 + peelBSearchSteps P lo mid := by
            conv_lhs => rw [peelBSearchSteps]
            simp [hlt, hpm, mid]
          rw [hbs]
          have hleft : mid - lo + 1 ≤ 2 ^ k := by
            unfold mid; rw [hpow_eq] at hle; omega
          have hrec := ih lo mid hleft
          omega
        · have hbs : peelBSearchSteps P lo hi = 1 + peelBSearchSteps P (mid + 1) hi := by
            conv_lhs => rw [peelBSearchSteps]
            simp [hlt, hpm, mid]
          rw [hbs]
          have hright : hi - (mid + 1) + 1 ≤ 2 ^ k := by
            unfold mid; rw [hpow_eq] at hle; omega
          have hrec := ih (mid + 1) hi hright
          omega
      · have hbs : peelBSearchSteps P lo hi = 0 := by
          conv_lhs => rw [peelBSearchSteps]
          simp [hlt]
        rw [hbs]
        exact Nat.zero_le _
  refine ⟨fun lo hi hle hPhi => hbsearch (hi - lo) lo hi rfl hle hPhi, hsteps, ?_⟩
  intro l hl
  have htrue : (peelRoundTree l true).nu = (l : ℝ) - 1 / 2 := by
    unfold peelRoundTree
    simp only [ite_true, peelTree_step_iterate_nu]
    have hsub : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by rw [Nat.cast_sub hl, Nat.cast_one]
    have he : PeelTree.empty.nu = 1 / 2 := rfl
    rw [hsub, he]
    ring
  have hfalse : (peelRoundTree l false).nu = (l : ℝ) := by
    unfold peelRoundTree
    simp only [Bool.false_eq_true, ite_false, peelTree_step_iterate_nu]
    have ht : PeelTree.term.nu = 0 := rfl
    rw [ht]
    ring
  have htrue1 : (peelRoundTree (l + 1) true).nu = (l : ℝ) + 1 / 2 := by
    unfold peelRoundTree
    simp only [ite_true, peelTree_step_iterate_nu]
    have he : PeelTree.empty.nu = 1 / 2 := rfl
    rw [Nat.add_sub_cancel, he]
  refine ⟨htrue, hfalse, ?_, ?_⟩
  · rw [htrue, hfalse]; linarith
  · rw [hfalse, htrue1]; linarith

end ClaimI16

end UMT3.Ch10
