/-
Copyright (c) 2026 UMT-3 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-3 Contributors
-/
module

public import UMT3.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Chapter 9: Exact Compatibility, Design Identifiability, and One-Port Geometry

Formalization of Claims `I9`, `I10`, `H6`, `I11`, `I12`, and `I13` from the UMT-3 monograph:
- `I9`: Exact unpowered 3-way compatibility test (`INCOMPATIBLE` / `AMBIGUOUS` / `IDENTIFIABLE`)
  via trace-free involutions `q(T) = -det T`, bipartite vs odd-cycle normalization, rank-one line
  equations, and explicit odd-cycle skew & Jordan nilpotent obstructions.
- `I10`: Design identifiability iff connected + (4th-order block or CAF cycle), instability of
  exact ambiguity under positive perturbations, and measured incompatibility gate `(49)`.
- `H6`: Exact one-port two-real-source IQ manifold characterization iff moment involutions share
  a common purely imaginary first diagonal `(T_f)_{11} = i * t`.
- `I11`: One-port 3-way signed-interval + fiber counting rules and unique CAF-tree witness `(55)`.
- `I12`: Quantitative one-port stability (`O(r + M δ)` regular vs `O(√(r + M δ))` double-root)
  and explicit Hölder-1/2 non-Lipschitz double-root obstruction `(58)`.
- `I13`: Differentiable sparse chart parameter bounds `(H0, H1, H2)`, frozen-row tangent rank,
  finite-dimensional contraction & quadratic Newton convergence, and escaping regular solutions.
-/

@[expose] public section

namespace UMT3.Ch09

open scoped BigOperators
open Filter

/-! ## Section 1: 2x2 Complex Matrices, Trace-Free Involutions, and Norms -/

section MatrixKernels

/-- Explicit 2x2 complex matrix constructor by entries `(a, b; c, d)`. -/
def mat2C (a b c d : ℂ) : Fin 2 → Fin 2 → ℂ
  | 0, 0 => a
  | 0, 1 => b
  | 1, 0 => c
  | 1, 1 => d

/-- 2x2 complex identity matrix. -/
def id2C : Fin 2 → Fin 2 → ℂ :=
  mat2C 1 0 0 1

/-- Complex conjugate transpose `Mᴴ` of a 2x2 matrix. -/
def adjoint2C (M : Fin 2 → Fin 2 → ℂ) : Fin 2 → Fin 2 → ℂ :=
  fun i j => starRingEnd ℂ (M j i)

/-- Classical 2x2 adjugate matrix `adj(M)`. -/
def adjugate2C (M : Fin 2 → Fin 2 → ℂ) : Fin 2 → Fin 2 → ℂ :=
  mat2C (M 1 1) (-M 0 1) (-M 1 0) (M 0 0)

/-- Trace of a 2x2 complex matrix. -/
def trace2C (M : Fin 2 → Fin 2 → ℂ) : ℂ :=
  M 0 0 + M 1 1

/-- Squared Frobenius norm of a 2x2 complex matrix. -/
def frobSq2C (M : Fin 2 → Fin 2 → ℂ) : ℝ :=
  Complex.normSq (M 0 0) + Complex.normSq (M 0 1) +
    Complex.normSq (M 1 0) + Complex.normSq (M 1 1)

/-- Matrix-vector product on `Fin 2 → ℂ`. -/
def mulVec2C (M : Fin 2 → Fin 2 → ℂ) (v : Fin 2 → ℂ) : Fin 2 → ℂ
  | 0 => M 0 0 * v 0 + M 0 1 * v 1
  | 1 => M 1 0 * v 0 + M 1 1 * v 1

/-- Outer product `a bᴴ` on `Fin 2 → ℂ`. -/
def outer2C (a b : Fin 2 → ℂ) : Fin 2 → Fin 2 → ℂ :=
  fun i j => a i * starRingEnd ℂ (b j)

/-- Trace-free 2x2 complex matrix `(p, b; c, -p)`. -/
@[ext]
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

/-- Negation `-T` of a trace-free matrix. -/
def Traceless2C.neg (T : Traceless2C) : Traceless2C :=
  ⟨-T.p, -T.b, -T.c⟩

/-- Complex scalar multiplication `z • T`. -/
def Traceless2C.smul (z : ℂ) (T : Traceless2C) : Traceless2C :=
  ⟨z * T.p, z * T.b, z * T.c⟩

/-- Linear combination `T₁ + t • T₂`. -/
def Traceless2C.addSmul (T₁ : Traceless2C) (t : ℂ) (T₂ : Traceless2C) : Traceless2C :=
  ⟨T₁.p + t * T₂.p, T₁.b + t * T₂.b, T₁.c + t * T₂.c⟩

/-- Squared Frobenius norm `‖T‖_F² = 2|p|² + |b|² + |c|²`. -/
def Traceless2C.frobSq (T : Traceless2C) : ℝ :=
  2 * Complex.normSq T.p + Complex.normSq T.b + Complex.normSq T.c

lemma forall_fin2 (P : Fin 2 → Prop) (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i := by
  intro i
  rcases i with ⟨_ | _ | k, hk⟩
  · exact h0
  · exact h1
  · omega

lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | _, _⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exfalso; omega

lemma mat2C_eq_iff (A B : Fin 2 → Fin 2 → ℂ) :
    A = B ↔ A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 := by
  constructor
  · intro h
    subst h
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h00, h01, h10, h11⟩
    funext i j
    refine forall_fin2 (fun r => A r j = B r j) ?_ ?_ i
    · exact forall_fin2 (fun s => A 0 s = B 0 s) h00 h01 j
    · exact forall_fin2 (fun s => A 1 s = B 1 s) h10 h11 j

lemma vec2C_eq_iff (u v : Fin 2 → ℂ) :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 := by
  constructor
  · intro h
    subst h
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    funext i
    exact forall_fin2 (fun r => u r = v r) h0 h1 i

lemma traceless2C_trace (T : Traceless2C) : trace2C T.toMat = 0 := by
  unfold trace2C Traceless2C.toMat mat2C
  ring

lemma traceless2C_det (T : Traceless2C) : det2C T.toMat = -T.q := by
  unfold det2C Traceless2C.toMat Traceless2C.q mat2C
  ring

lemma traceless2C_sq (T : Traceless2C) :
    cMatMul T.toMat T.toMat = fun i j => T.q * id2C i j := by
  rw [mat2C_eq_iff]
  unfold cMatMul Traceless2C.toMat Traceless2C.q id2C mat2C
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Fin.sum_univ_two, Fin.isValue] <;> ring

lemma traceless2C_q_neg (T : Traceless2C) : T.neg.q = T.q := by
  unfold Traceless2C.neg Traceless2C.q
  ring

lemma traceless2C_q_smul (z : ℂ) (T : Traceless2C) : (T.smul z).q = z ^ 2 * T.q := by
  unfold Traceless2C.smul Traceless2C.q
  ring

lemma cMatMul_adjugate2C_left (M : Fin 2 → Fin 2 → ℂ) :
    cMatMul (adjugate2C M) M = fun i j => det2C M * id2C i j := by
  rw [mat2C_eq_iff]
  unfold cMatMul adjugate2C det2C id2C mat2C
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Fin.sum_univ_two, Fin.isValue] <;> ring

lemma cMatMul_adjugate2C_right (M : Fin 2 → Fin 2 → ℂ) :
    cMatMul M (adjugate2C M) = fun i j => det2C M * id2C i j := by
  rw [mat2C_eq_iff]
  unfold cMatMul adjugate2C det2C id2C mat2C
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Fin.sum_univ_two, Fin.isValue] <;> ring

lemma cMatMul_assoc (A B C : Fin 2 → Fin 2 → ℂ) :
    cMatMul (cMatMul A B) C = cMatMul A (cMatMul B C) := by
  funext i k
  unfold cMatMul
  simp only [Fin.sum_univ_two, Fin.isValue]
  ring

lemma frobSq2C_nonneg (M : Fin 2 → Fin 2 → ℂ) : 0 ≤ frobSq2C M := by
  unfold frobSq2C
  linarith [Complex.normSq_nonneg (M 0 0), Complex.normSq_nonneg (M 0 1),
    Complex.normSq_nonneg (M 1 0), Complex.normSq_nonneg (M 1 1)]

lemma frobSq2C_toMat (T : Traceless2C) : frobSq2C T.toMat = T.frobSq := by
  unfold frobSq2C Traceless2C.toMat Traceless2C.frobSq mat2C
  rw [Complex.normSq_neg]
  ring

lemma frobSq2C_adjoint (M : Fin 2 → Fin 2 → ℂ) : frobSq2C (adjoint2C M) = frobSq2C M := by
  unfold frobSq2C adjoint2C
  simp only [Complex.normSq_conj]
  ring

lemma normSq_add_mul_lagrange (z u w v : ℂ) :
    Complex.normSq (z * w + u * v) ≤
      (Complex.normSq z + Complex.normSq u) * (Complex.normSq w + Complex.normSq v) := by
  have hlag :
      (Complex.normSq z + Complex.normSq u) * (Complex.normSq w + Complex.normSq v) -
        Complex.normSq (z * w + u * v) =
      Complex.normSq (z * starRingEnd ℂ v - u * starRingEnd ℂ w) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  linarith [Complex.normSq_nonneg (z * starRingEnd ℂ v - u * starRingEnd ℂ w)]

lemma frobSq2C_cMatMul_le (A B : Fin 2 → Fin 2 → ℂ) :
    frobSq2C (cMatMul A B) ≤ frobSq2C A * frobSq2C B := by
  unfold frobSq2C cMatMul
  simp only [Fin.sum_univ_two, Fin.isValue]
  have h00 := normSq_add_mul_lagrange (A 0 0) (A 0 1) (B 0 0) (B 1 0)
  have h01 := normSq_add_mul_lagrange (A 0 0) (A 0 1) (B 0 1) (B 1 1)
  have h10 := normSq_add_mul_lagrange (A 1 0) (A 1 1) (B 0 0) (B 1 0)
  have h11 := normSq_add_mul_lagrange (A 1 0) (A 1 1) (B 0 1) (B 1 1)
  linarith

lemma frobSq2C_sub_le (A B : Fin 2 → Fin 2 → ℂ) :
    frobSq2C (fun i j => A i j - B i j) ≤ 2 * frobSq2C A + 2 * frobSq2C B := by
  have hpair : ∀ z w : ℂ,
      Complex.normSq (z - w) ≤ 2 * Complex.normSq z + 2 * Complex.normSq w := by
    intro z w
    have hdiff : 2 * Complex.normSq z + 2 * Complex.normSq w - Complex.normSq (z - w) =
        Complex.normSq (z + w) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im]
      ring
    linarith [Complex.normSq_nonneg (z + w)]
  unfold frobSq2C
  linarith [hpair (A 0 0) (B 0 0), hpair (A 0 1) (B 0 1),
    hpair (A 1 0) (B 1 0), hpair (A 1 1) (B 1 1)]

/-- Every nonzero complex number has a complex square root. -/
lemma exists_csqrt_of_ne_zero {w : ℂ} (hw : w ≠ 0) : ∃ z : ℂ, z ^ 2 = w := by
  set r : ℝ := Real.sqrt (w.re ^ 2 + w.im ^ 2)
  have hns : 0 < w.re ^ 2 + w.im ^ 2 := by
    have h0 : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
    rw [Complex.normSq_apply] at h0
    linarith
  have hr_sq : r ^ 2 = w.re ^ 2 + w.im ^ 2 := Real.sq_sqrt (le_of_lt hns)
  have hr_ge_re : |w.re| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w.im])
  have hre_plus : 0 ≤ (r + w.re) / 2 := by
    linarith [neg_abs_le w.re, hr_ge_re]
  have hre_minus : 0 ≤ (r - w.re) / 2 := by
    linarith [le_abs_self w.re, hr_ge_re]
  let x : ℝ := Real.sqrt ((r + w.re) / 2)
  let y0 : ℝ := Real.sqrt ((r - w.re) / 2)
  have hxsq : x ^ 2 = (r + w.re) / 2 := Real.sq_sqrt hre_plus
  have hy0sq : y0 ^ 2 = (r - w.re) / 2 := Real.sq_sqrt hre_minus
  have hxy_sq : (2 * x * y0) ^ 2 = w.im ^ 2 := by
    calc
      (2 * x * y0) ^ 2 = 4 * x ^ 2 * y0 ^ 2 := by ring
      _ = 4 * ((r + w.re) / 2) * ((r - w.re) / 2) := by rw [hxsq, hy0sq]
      _ = r ^ 2 - w.re ^ 2 := by ring
      _ = w.im ^ 2 := by linarith [hr_sq]
  have hprod_nonneg : 0 ≤ 2 * x * y0 := by
    have hx0 : 0 ≤ x := Real.sqrt_nonneg _
    have hy0_nn : 0 ≤ y0 := Real.sqrt_nonneg _
    nlinarith
  rcases le_total 0 w.im with him | him
  · have hxy_eq : 2 * x * y0 = w.im := by
      have habs : |2 * x * y0| = |w.im| := by
        rw [← Real.sqrt_sq_eq_abs, hxy_sq, Real.sqrt_sq_eq_abs]
      rwa [abs_of_nonneg hprod_nonneg, abs_of_nonneg him] at habs
    refine ⟨⟨x, y0⟩, ?_⟩
    apply Complex.ext
    · simp only [sq, Complex.mul_re]
      linarith [hxsq, hy0sq]
    · simp only [sq, Complex.mul_im]
      linarith [hxy_eq]
  · have hxy_eq : 2 * x * (-y0) = w.im := by
      have habs : |2 * x * y0| = |w.im| := by
        rw [← Real.sqrt_sq_eq_abs, hxy_sq, Real.sqrt_sq_eq_abs]
      rw [abs_of_nonneg hprod_nonneg, abs_of_nonpos him] at habs
      linarith
    refine ⟨⟨x, -y0⟩, ?_⟩
    apply Complex.ext
    · simp only [sq, Complex.mul_re]
      linarith [hxsq, hy0sq]
    · simp only [sq, Complex.mul_im]
      linarith [hxy_eq]

end MatrixKernels

/-! ## Section 2: Claim I9 — Unpowered Three-Way Compatibility Test -/

section ClaimI9

/-- Directed pair-slice edge `(src, dst, L)` for intertwining relation `T_src * L = L * T_dstᴴ`. -/
structure PairEdge (n : ℕ) where
  src : Fin n
  dst : Fin n
  mat : Fin 2 → Fin 2 → ℂ

/-- Intertwining equation `T_f L = L T_gᴴ` for a pair edge. -/
def Intertwines {n : ℕ} (T : Fin n → Traceless2C) (e : PairEdge n) : Prop :=
  cMatMul (T e.src).toMat e.mat = cMatMul e.mat (adjoint2C (T e.dst).toMat)

/-- Compatibility of a `Traceless2C` tuple on a list of pair edges: `Intertwines` and `q = 1`. -/
def IsCompatibleTuple {n : ℕ} (edges : List (PairEdge n)) (T : Fin n → Traceless2C) : Prop :=
  (∀ f : Fin n, (T f).q = 1) ∧ (∀ e ∈ edges, Intertwines T e)

/-- Negation of a full tuple `f ↦ -T f`. -/
def negTuple {n : ℕ} (T : Fin n → Traceless2C) : Fin n → Traceless2C :=
  fun f => (T f).neg

/-- Three-way decision outcome for exact unpowered compatibility. -/
inductive ThreeWayOutcome (n : ℕ)
  | incompatible : ThreeWayOutcome n
  | ambiguous (T₁ T₂ : Fin n → Traceless2C) : ThreeWayOutcome n
  | identifiable (T : Fin n → Traceless2C) : ThreeWayOutcome n

/-- Positive contribution projector `P⁺ = (I + T) / 2`. -/
noncomputable def projPlus (T : Traceless2C) : Fin 2 → Fin 2 → ℂ :=
  fun i j => (id2C i j + T.toMat i j) / 2

/-- Negative contribution projector `P⁻ = (I - T) / 2`. -/
noncomputable def projMinus (T : Traceless2C) : Fin 2 → Fin 2 → ℂ :=
  fun i j => (id2C i j - T.toMat i j) / 2

/-- **Claim I9 (Equation 46)**: Invertible intertwining forces `q(T_f) = conj(q(T_g))`. -/
theorem i9_intertwine_q_conj {n : ℕ} (T : Fin n → Traceless2C) (e : PairEdge n)
    (hint : Intertwines T e) (hdet : det2C e.mat ≠ 0) :
    (T e.src).q = starRingEnd ℂ (T e.dst).q := by
  have hsq_eq : cMatMul (cMatMul (T e.src).toMat (T e.src).toMat) e.mat =
      cMatMul e.mat (cMatMul (adjoint2C (T e.dst).toMat) (adjoint2C (T e.dst).toMat)) := by
    calc
      cMatMul (cMatMul (T e.src).toMat (T e.src).toMat) e.mat
          = cMatMul (T e.src).toMat (cMatMul (T e.src).toMat e.mat) := cMatMul_assoc _ _ _
      _ = cMatMul (T e.src).toMat (cMatMul e.mat (adjoint2C (T e.dst).toMat)) := by rw [hint]
      _ = cMatMul (cMatMul (T e.src).toMat e.mat) (adjoint2C (T e.dst).toMat) :=
            (cMatMul_assoc _ _ _).symm
      _ = cMatMul (cMatMul e.mat (adjoint2C (T e.dst).toMat)) (adjoint2C (T e.dst).toMat) := by
            rw [hint]
      _ = cMatMul e.mat (cMatMul (adjoint2C (T e.dst).toMat) (adjoint2C (T e.dst).toMat)) :=
            cMatMul_assoc _ _ _
  have hadj_sq : cMatMul (adjoint2C (T e.dst).toMat) (adjoint2C (T e.dst).toMat) =
      fun i j => starRingEnd ℂ (T e.dst).q * id2C i j := by
    rw [mat2C_eq_iff]
    unfold cMatMul adjoint2C Traceless2C.toMat Traceless2C.q id2C mat2C
    simp only [Fin.sum_univ_two, Fin.isValue, map_add, map_pow, map_mul, map_neg]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  rw [traceless2C_sq, hadj_sq] at hsq_eq
  have hmul_adj := congrArg (fun X => cMatMul (adjugate2C e.mat) X) hsq_eq
  have hlhs : cMatMul (adjugate2C e.mat) (cMatMul (fun i j => (T e.src).q * id2C i j) e.mat) =
      fun i j => (T e.src).q * (det2C e.mat * id2C i j) := by
    rw [← cMatMul_assoc]
    have hscale : cMatMul (adjugate2C e.mat) (fun i j => (T e.src).q * id2C i j) =
        fun i j => (T e.src).q * adjugate2C e.mat i j := by
      funext i j
      unfold cMatMul id2C mat2C
      rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        (simp only [Fin.sum_univ_two, Fin.isValue]; ring)
    rw [hscale]
    funext i j
    have hm := congrFun (congrFun (cMatMul_adjugate2C_left e.mat) i) j
    unfold cMatMul at hm ⊢
    simp only [Fin.sum_univ_two] at hm ⊢
    linear_combination (T e.src).q * hm
  have hrhs : cMatMul (adjugate2C e.mat)
      (cMatMul e.mat (fun i j => starRingEnd ℂ (T e.dst).q * id2C i j)) =
      fun i j => starRingEnd ℂ (T e.dst).q * (det2C e.mat * id2C i j) := by
    rw [← cMatMul_assoc, cMatMul_adjugate2C_left]
    funext i j
    unfold cMatMul id2C mat2C
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one j with rfl | rfl <;>
      (simp only [Fin.sum_univ_two, Fin.isValue]; ring)
  rw [hlhs, hrhs] at hmul_adj
  have h00 := congrFun (congrFun hmul_adj 0) 0
  have hid00 : id2C 0 0 = 1 := rfl
  rw [hid00, mul_one] at h00
  exact mul_right_cancel₀ hdet h00

/-- **Claim I9 (Projector Correspondence)**: At `q(T) = 1`, `P⁺, P⁻` are complementary trace-1
idempotents and projector intertwining is equivalent to involution intertwining. -/
theorem i9_normalized_iff_proj_pair {n : ℕ} (T : Fin n → Traceless2C)
    (hq : ∀ f, (T f).q = 1) :
    (∀ f, cMatMul (projPlus (T f)) (projPlus (T f)) = projPlus (T f) ∧
          cMatMul (projPlus (T f)) (projMinus (T f)) = (fun _ _ => 0) ∧
          (∀ i j, projPlus (T f) i j + projMinus (T f) i j = id2C i j) ∧
          trace2C (projPlus (T f)) = 1) ∧
    (∀ e : PairEdge n,
      cMatMul (projPlus (T e.src)) e.mat = cMatMul e.mat (adjoint2C (projPlus (T e.dst))) ↔
        Intertwines T e) := by
  constructor
  · intro f
    have hqf : (T f).p ^ 2 + (T f).b * (T f).c = 1 := hq f
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mat2C_eq_iff]
      unfold cMatMul projPlus id2C Traceless2C.toMat mat2C
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Fin.sum_univ_two, Fin.isValue]
      · linear_combination hqf / 4
      · ring
      · ring
      · linear_combination hqf / 4
    · rw [mat2C_eq_iff]
      unfold cMatMul projPlus projMinus id2C Traceless2C.toMat mat2C
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Fin.sum_univ_two, Fin.isValue]
      · linear_combination -hqf / 4
      · ring
      · ring
      · linear_combination -hqf / 4
    · intro i j
      unfold projPlus projMinus
      ring
    · unfold trace2C projPlus id2C Traceless2C.toMat mat2C
      ring
  · intro e
    unfold Intertwines
    rw [mat2C_eq_iff, mat2C_eq_iff]
    unfold cMatMul projPlus adjoint2C id2C Traceless2C.toMat mat2C
    simp only [Fin.sum_univ_two, Fin.isValue, map_div₀, map_add,
      map_one, map_zero, map_ofNat]
    constructor
    · rintro ⟨h00, h01, h10, h11⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · linear_combination 2 * h00
      · linear_combination 2 * h01
      · linear_combination 2 * h10
      · linear_combination 2 * h11
    · rintro ⟨h00, h01, h10, h11⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · linear_combination h00 / 2
      · linear_combination h01 / 2
      · linear_combination h10 / 2
      · linear_combination h11 / 2

/-- **Claim I9 (Bipartite Scaling Normalization)**: On a bipartite graph with a root `r`
having nonzero `q(T r)`, scaling even vertices by `z` and odd vertices by `z̄` normalizes
`q` to `1` on the root while preserving all intertwining equations. -/
theorem i9_bipartite_normalization {n : ℕ} (edges : List (PairEdge n))
    (parity : Fin n → Bool) (hbip : ∀ e ∈ edges, parity e.src ≠ parity e.dst)
    (T : Fin n → Traceless2C) (hcomp : ∀ e ∈ edges, Intertwines T e)
    (r : Fin n) (hq_ne : (T r).q ≠ 0) :
    ∃ T' : Fin n → Traceless2C,
      (T' r).q = 1 ∧ (∀ e ∈ edges, Intertwines T' e) := by
  have hinv_ne : (T r).q⁻¹ ≠ 0 := inv_ne_zero hq_ne
  obtain ⟨z, hz⟩ := exists_csqrt_of_ne_zero hinv_ne
  have hqz : z ^ 2 * (T r).q = 1 := by
    rw [hz, inv_mul_cancel₀ hq_ne]
  let T' : Fin n → Traceless2C := fun f =>
    (T f).smul (if parity f = parity r then z else starRingEnd ℂ z)
  refine ⟨T', ?_, ?_⟩
  · rw [traceless2C_q_smul]
    have hite : (if parity r = parity r then z else starRingEnd ℂ z) = z := by simp
    rw [hite]
    exact hqz
  · intro e he
    have hdiff := hbip e he
    have hint := hcomp e he
    unfold Intertwines at hint ⊢
    rw [mat2C_eq_iff] at hint ⊢
    rcases hint with ⟨h00, h01, h10, h11⟩
    unfold T'
    unfold Traceless2C.smul
    unfold cMatMul adjoint2C Traceless2C.toMat mat2C
      at h00 h01 h10 h11 ⊢
    simp only [Fin.sum_univ_two, Fin.isValue, map_mul, map_neg] at h00 h01 h10 h11 ⊢
    by_cases hs : parity e.src = parity r
    · have hd : parity e.dst ≠ parity r := fun h => hdiff (hs.trans h.symm)
      have hite1 : (if parity e.src = parity r then z else starRingEnd ℂ z) = z := by simp [hs]
      have hite2 : (if parity e.dst = parity r then z else starRingEnd ℂ z) =
          starRingEnd ℂ z := by simp [hd]
      rw [hite1, hite2]
      have hconj : starRingEnd ℂ (starRingEnd ℂ z) = z :=
        Complex.ext (by simp) (by simp)
      rw [hconj]
      refine ⟨?_, ?_, ?_, ?_⟩
      · linear_combination z * h00
      · linear_combination z * h01
      · linear_combination z * h10
      · linear_combination z * h11
    · have hd : parity e.dst = parity r := by
        cases hps : parity e.src <;> cases hpd : parity e.dst <;> cases hpr : parity r <;>
          simp_all
      have hite1 : (if parity e.src = parity r then z else starRingEnd ℂ z) =
          starRingEnd ℂ z := by simp [hs]
      have hite2 : (if parity e.dst = parity r then z else starRingEnd ℂ z) = z := by simp [hd]
      rw [hite1, hite2]
      refine ⟨?_, ?_, ?_, ?_⟩
      · linear_combination starRingEnd ℂ z * h00
      · linear_combination starRingEnd ℂ z * h01
      · linear_combination starRingEnd ℂ z * h10
      · linear_combination starRingEnd ℂ z * h11

/-- **Claim I9 (Real Scaling Normalization)**: Any solution with real positive `q(T r) > 0`
rescales by `1 / √(q(T r))` while preserving all intertwining equations. -/
theorem i9_real_normalization {n : ℕ} (edges : List (PairEdge n))
    (T : Fin n → Traceless2C) (hcomp : ∀ e ∈ edges, Intertwines T e)
    (r : Fin n) (hq_im : (T r).q.im = 0) (hq_pos : 0 < (T r).q.re) :
    ∃ T' : Fin n → Traceless2C,
      (T' r).q = 1 ∧ (∀ e ∈ edges, Intertwines T' e) := by
  let s : ℝ := 1 / Real.sqrt (T r).q.re
  have hs_sq : (s : ℂ) ^ 2 * (T r).q = 1 := by
    have hsqrt_pos : 0 < Real.sqrt (T r).q.re := Real.sqrt_pos.mpr hq_pos
    have hq_eq : (T r).q = ((T r).q.re : ℂ) :=
      Complex.ext rfl (by simp only [Complex.ofReal_im]; exact hq_im)
    rw [hq_eq]
    apply Complex.ext
    · simp only [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, Complex.one_re, s]
      have hsq : Real.sqrt (T r).q.re * Real.sqrt (T r).q.re = (T r).q.re :=
        Real.mul_self_sqrt (le_of_lt hq_pos)
      field_simp [hsqrt_pos.ne']
      linarith [hsq]
    · simp only [sq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        Complex.one_im]
      ring
  refine ⟨fun f => (T f).smul (s : ℂ), ?_, ?_⟩
  · rw [traceless2C_q_smul]
    exact hs_sq
  · intro e he
    have hint := hcomp e he
    unfold Intertwines at hint ⊢
    rw [mat2C_eq_iff] at hint ⊢
    rcases hint with ⟨h00, h01, h10, h11⟩
    unfold Traceless2C.smul
    unfold cMatMul adjoint2C Traceless2C.toMat mat2C at h00 h01 h10 h11 ⊢
    simp only [Fin.sum_univ_two, Fin.isValue, map_mul, map_neg, Complex.conj_ofReal]
      at h00 h01 h10 h11 ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (s : ℂ) * h00
    · linear_combination (s : ℂ) * h01
    · linear_combination (s : ℂ) * h10
    · linear_combination (s : ℂ) * h11

/-- **Claim I9 (Equation 48, Rank-One Line Law)**: For a rank-one block `L = a bᴴ` with nonzero
`a, b : Fin 2 → ℂ`, `T_f L = L T_gᴴ` iff `a` and `b` are eigenvectors with conjugate eigenvalues
`z` and `conj z`, and at `q = 1` these eigenvalues belong to `{1, -1}`. -/
theorem i9_rank_one_line_characterization (T_f T_g : Traceless2C) (a b : Fin 2 → ℂ)
    (ha : a 0 ≠ 0 ∨ a 1 ≠ 0) (hb : b 0 ≠ 0 ∨ b 1 ≠ 0) :
    (cMatMul T_f.toMat (outer2C a b) = cMatMul (outer2C a b) (adjoint2C T_g.toMat) ↔
      ∃ z : ℂ, mulVec2C T_f.toMat a = (fun i => z * a i) ∧
               mulVec2C T_g.toMat b = (fun i => starRingEnd ℂ z * b i)) ∧
    (∀ z : ℂ, T_f.q = 1 → mulVec2C T_f.toMat a = (fun i => z * a i) → z = 1 ∨ z = -1) := by
  constructor
  · constructor
    · intro hmat
      have hfactor : ∀ i j,
          mulVec2C T_f.toMat a i * starRingEnd ℂ (b j) =
            a i * starRingEnd ℂ (mulVec2C T_g.toMat b j) := by
        intro i j
        have hij := congrFun (congrFun hmat i) j
        unfold cMatMul outer2C adjoint2C at hij
        unfold mulVec2C
        unfold Traceless2C.toMat mat2C at hij ⊢
        rcases fin2_eq_zero_or_one i with rfl | rfl <;>
          rcases fin2_eq_zero_or_one j with rfl | rfl <;>
          (simp only [Fin.sum_univ_two, Fin.isValue, map_add, map_mul, map_neg] at hij ⊢;
           linear_combination hij)
      have hex_z : ∃ z : ℂ, mulVec2C T_f.toMat a = (fun i => z * a i) := by
        rcases ha with ha0 | ha1
        · refine ⟨mulVec2C T_f.toMat a 0 / a 0, ?_⟩
          rw [vec2C_eq_iff]
          refine ⟨by field_simp [ha0], ?_⟩
          rcases hb with hb0 | hb1
          · have hb0' : starRingEnd ℂ (b 0) ≠ 0 := fun hc =>
              hb0 ((starRingEnd ℂ).injective (by rw [hc, map_zero]))
            have h00 := hfactor 0 0
            have h10 := hfactor 1 0
            field_simp [ha0]
            have hcross : (mulVec2C T_f.toMat a 1 * a 0 - mulVec2C T_f.toMat a 0 * a 1) *
                starRingEnd ℂ (b 0) = 0 := by
              calc
                (mulVec2C T_f.toMat a 1 * a 0 - mulVec2C T_f.toMat a 0 * a 1) *
                    starRingEnd ℂ (b 0)
                    = (mulVec2C T_f.toMat a 1 * starRingEnd ℂ (b 0)) * a 0 -
                        a 1 * (mulVec2C T_f.toMat a 0 * starRingEnd ℂ (b 0)) := by ring
                _ = (a 1 * starRingEnd ℂ (mulVec2C T_g.toMat b 0)) * a 0 -
                      a 1 * (a 0 * starRingEnd ℂ (mulVec2C T_g.toMat b 0)) := by rw [h10, h00]
                _ = 0 := by ring
            have hzero := (mul_eq_zero.mp hcross).resolve_right hb0'
            linear_combination hzero
          · have hb1' : starRingEnd ℂ (b 1) ≠ 0 := fun hc =>
              hb1 ((starRingEnd ℂ).injective (by rw [hc, map_zero]))
            have h01 := hfactor 0 1
            have h11 := hfactor 1 1
            field_simp [ha0]
            have hcross : (mulVec2C T_f.toMat a 1 * a 0 - mulVec2C T_f.toMat a 0 * a 1) *
                starRingEnd ℂ (b 1) = 0 := by
              calc
                (mulVec2C T_f.toMat a 1 * a 0 - mulVec2C T_f.toMat a 0 * a 1) *
                    starRingEnd ℂ (b 1)
                    = (mulVec2C T_f.toMat a 1 * starRingEnd ℂ (b 1)) * a 0 -
                        a 1 * (mulVec2C T_f.toMat a 0 * starRingEnd ℂ (b 1)) := by ring
                _ = (a 1 * starRingEnd ℂ (mulVec2C T_g.toMat b 1)) * a 0 -
                      a 1 * (a 0 * starRingEnd ℂ (mulVec2C T_g.toMat b 1)) := by rw [h11, h01]
                _ = 0 := by ring
            have hzero := (mul_eq_zero.mp hcross).resolve_right hb1'
            linear_combination hzero
        · refine ⟨mulVec2C T_f.toMat a 1 / a 1, ?_⟩
          rw [vec2C_eq_iff]
          refine ⟨?_, by field_simp [ha1]⟩
          rcases hb with hb0 | hb1
          · have hb0' : starRingEnd ℂ (b 0) ≠ 0 := fun hc =>
              hb0 ((starRingEnd ℂ).injective (by rw [hc, map_zero]))
            have h00 := hfactor 0 0
            have h10 := hfactor 1 0
            field_simp [ha1]
            have hcross : (mulVec2C T_f.toMat a 0 * a 1 - mulVec2C T_f.toMat a 1 * a 0) *
                starRingEnd ℂ (b 0) = 0 := by
              calc
                (mulVec2C T_f.toMat a 0 * a 1 - mulVec2C T_f.toMat a 1 * a 0) *
                    starRingEnd ℂ (b 0)
                    = (mulVec2C T_f.toMat a 0 * starRingEnd ℂ (b 0)) * a 1 -
                        a 0 * (mulVec2C T_f.toMat a 1 * starRingEnd ℂ (b 0)) := by ring
                _ = (a 0 * starRingEnd ℂ (mulVec2C T_g.toMat b 0)) * a 1 -
                      a 0 * (a 1 * starRingEnd ℂ (mulVec2C T_g.toMat b 0)) := by rw [h00, h10]
                _ = 0 := by ring
            have hzero := (mul_eq_zero.mp hcross).resolve_right hb0'
            linear_combination hzero
          · have hb1' : starRingEnd ℂ (b 1) ≠ 0 := fun hc =>
              hb1 ((starRingEnd ℂ).injective (by rw [hc, map_zero]))
            have h01 := hfactor 0 1
            have h11 := hfactor 1 1
            field_simp [ha1]
            have hcross : (mulVec2C T_f.toMat a 0 * a 1 - mulVec2C T_f.toMat a 1 * a 0) *
                starRingEnd ℂ (b 1) = 0 := by
              calc
                (mulVec2C T_f.toMat a 0 * a 1 - mulVec2C T_f.toMat a 1 * a 0) *
                    starRingEnd ℂ (b 1)
                    = (mulVec2C T_f.toMat a 0 * starRingEnd ℂ (b 1)) * a 1 -
                        a 0 * (mulVec2C T_f.toMat a 1 * starRingEnd ℂ (b 1)) := by ring
                _ = (a 0 * starRingEnd ℂ (mulVec2C T_g.toMat b 1)) * a 1 -
                      a 0 * (a 1 * starRingEnd ℂ (mulVec2C T_g.toMat b 1)) := by rw [h01, h11]
                _ = 0 := by ring
            have hzero := (mul_eq_zero.mp hcross).resolve_right hb1'
            linear_combination hzero
      obtain ⟨z, hz⟩ := hex_z
      refine ⟨z, hz, ?_⟩
      rw [vec2C_eq_iff]
      have hconj_eq : ∀ j : Fin 2,
          starRingEnd ℂ (mulVec2C T_g.toMat b j) = starRingEnd ℂ (starRingEnd ℂ z * b j) := by
        intro j
        have hzz : starRingEnd ℂ (starRingEnd ℂ z) = z :=
          Complex.ext (by simp) (by simp)
        by_cases ha0 : a 0 ≠ 0
        · have hfac0 := hfactor 0 j
          have hz0 := congrFun hz 0
          rw [hz0] at hfac0
          have hcancel : a 0 * (z * starRingEnd ℂ (b j)) =
              a 0 * starRingEnd ℂ (mulVec2C T_g.toMat b j) := by
            linear_combination hfac0
          have hres := mul_left_cancel₀ ha0 hcancel
          rw [← hres, map_mul, hzz, mul_comm]
        · have ha1 : a 1 ≠ 0 := ha.resolve_left ha0
          have hfac1 := hfactor 1 j
          have hz1 := congrFun hz 1
          rw [hz1] at hfac1
          have hcancel : a 1 * (z * starRingEnd ℂ (b j)) =
              a 1 * starRingEnd ℂ (mulVec2C T_g.toMat b j) := by
            linear_combination hfac1
          have hres := mul_left_cancel₀ ha1 hcancel
          rw [← hres, map_mul, hzz, mul_comm]
      exact ⟨(starRingEnd ℂ).injective (hconj_eq 0), (starRingEnd ℂ).injective (hconj_eq 1)⟩
    · rintro ⟨z, hza, hzb⟩
      rw [mat2C_eq_iff]
      have ha0 := congrFun hza 0
      have ha1 := congrFun hza 1
      have hb0 := congrFun hzb 0
      have hb1 := congrFun hzb 1
      unfold mulVec2C Traceless2C.toMat mat2C at ha0 ha1 hb0 hb1
      dsimp only at ha0 ha1 hb0 hb1
      have hcb0 := congrArg (starRingEnd ℂ) hb0
      have hcb1 := congrArg (starRingEnd ℂ) hb1
      have hzz : starRingEnd ℂ (starRingEnd ℂ z) = z :=
        Complex.ext (by simp) (by simp)
      simp only [map_add, map_mul, map_neg, hzz] at hcb0 hcb1
      unfold cMatMul outer2C adjoint2C Traceless2C.toMat mat2C
      simp only [Fin.sum_univ_two, Fin.isValue, map_neg]
      refine ⟨?_, ?_, ?_, ?_⟩
      · calc
          T_f.p * (a 0 * starRingEnd ℂ (b 0)) + T_f.b * (a 1 * starRingEnd ℂ (b 0))
              = (T_f.p * a 0 + T_f.b * a 1) * starRingEnd ℂ (b 0) := by ring
          _ = (z * a 0) * starRingEnd ℂ (b 0) := by rw [ha0]
          _ = a 0 * (z * starRingEnd ℂ (b 0)) := by ring
          _ = a 0 * (starRingEnd ℂ T_g.p * starRingEnd ℂ (b 0) +
                starRingEnd ℂ T_g.b * starRingEnd ℂ (b 1)) := by rw [← hcb0]
          _ = a 0 * starRingEnd ℂ (b 0) * starRingEnd ℂ T_g.p +
                a 0 * starRingEnd ℂ (b 1) * starRingEnd ℂ T_g.b := by ring
      · calc
          T_f.p * (a 0 * starRingEnd ℂ (b 1)) + T_f.b * (a 1 * starRingEnd ℂ (b 1))
              = (T_f.p * a 0 + T_f.b * a 1) * starRingEnd ℂ (b 1) := by ring
          _ = (z * a 0) * starRingEnd ℂ (b 1) := by rw [ha0]
          _ = a 0 * (z * starRingEnd ℂ (b 1)) := by ring
          _ = a 0 * (starRingEnd ℂ T_g.c * starRingEnd ℂ (b 0) +
                -starRingEnd ℂ T_g.p * starRingEnd ℂ (b 1)) := by rw [← hcb1]
          _ = a 0 * starRingEnd ℂ (b 0) * starRingEnd ℂ T_g.c +
                a 0 * starRingEnd ℂ (b 1) * -starRingEnd ℂ T_g.p := by ring
      · calc
          T_f.c * (a 0 * starRingEnd ℂ (b 0)) + -T_f.p * (a 1 * starRingEnd ℂ (b 0))
              = (T_f.c * a 0 + -T_f.p * a 1) * starRingEnd ℂ (b 0) := by ring
          _ = (z * a 1) * starRingEnd ℂ (b 0) := by rw [ha1]
          _ = a 1 * (z * starRingEnd ℂ (b 0)) := by ring
          _ = a 1 * (starRingEnd ℂ T_g.p * starRingEnd ℂ (b 0) +
                starRingEnd ℂ T_g.b * starRingEnd ℂ (b 1)) := by rw [← hcb0]
          _ = a 1 * starRingEnd ℂ (b 0) * starRingEnd ℂ T_g.p +
                a 1 * starRingEnd ℂ (b 1) * starRingEnd ℂ T_g.b := by ring
      · calc
          T_f.c * (a 0 * starRingEnd ℂ (b 1)) + -T_f.p * (a 1 * starRingEnd ℂ (b 1))
              = (T_f.c * a 0 + -T_f.p * a 1) * starRingEnd ℂ (b 1) := by ring
          _ = (z * a 1) * starRingEnd ℂ (b 1) := by rw [ha1]
          _ = a 1 * (z * starRingEnd ℂ (b 1)) := by ring
          _ = a 1 * (starRingEnd ℂ T_g.c * starRingEnd ℂ (b 0) +
                -starRingEnd ℂ T_g.p * starRingEnd ℂ (b 1)) := by rw [← hcb1]
          _ = a 1 * starRingEnd ℂ (b 0) * starRingEnd ℂ T_g.c +
                a 1 * starRingEnd ℂ (b 1) * -starRingEnd ℂ T_g.p := by ring
  · intro z hq hza
    have ha0 := congrFun hza 0
    have ha1 := congrFun hza 1
    unfold mulVec2C Traceless2C.toMat mat2C at ha0 ha1
    dsimp only at ha0 ha1
    have hq_def : T_f.p ^ 2 + T_f.b * T_f.c = 1 := hq
    have hzsq0 : (z ^ 2 - 1) * a 0 = 0 := by
      linear_combination -(z + T_f.p) * ha0 - T_f.b * ha1 + a 0 * hq_def
    have hzsq1 : (z ^ 2 - 1) * a 1 = 0 := by
      linear_combination -(z - T_f.p) * ha1 - T_f.c * ha0 + a 1 * hq_def
    have hz2 : z ^ 2 - 1 = 0 := by
      rcases ha with h | h
      · exact (mul_eq_zero.mp hzsq0).resolve_right h
      · exact (mul_eq_zero.mp hzsq1).resolve_right h
    have hfact : (z - 1) * (z + 1) = 0 := by linear_combination hz2
    rcases mul_eq_zero.mp hfact with h | h
    · left; linear_combination h
    · right; linear_combination h

/-- **Claim I9 (Higher-Dimensional Kernel Ambiguity)**: In a real-linear kernel `K`, a second
independent direction yields an inequivalent normalized solution not equal to `T₀` or `-T₀`. -/
lemma intertwines_mat2C_iff {n : ℕ} (T : Fin n → Traceless2C) (f g : Fin n)
    (a b c d : ℂ) :
    Intertwines T ⟨f, g, mat2C a b c d⟩ ↔
      (T f).p * a + (T f).b * c =
        a * starRingEnd ℂ (T g).p + b * starRingEnd ℂ (T g).b ∧
      (T f).p * b + (T f).b * d =
        a * starRingEnd ℂ (T g).c - b * starRingEnd ℂ (T g).p ∧
      (T f).c * a - (T f).p * c =
        c * starRingEnd ℂ (T g).p + d * starRingEnd ℂ (T g).b ∧
      (T f).c * b - (T f).p * d =
        c * starRingEnd ℂ (T g).c - d * starRingEnd ℂ (T g).p := by
  unfold Intertwines
  rw [mat2C_eq_iff]
  unfold cMatMul adjoint2C Traceless2C.toMat mat2C
  simp only [Fin.sum_univ_two, Fin.isValue, map_neg]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)) <;>
    exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩

/-- **Claim I9 (Three-Way Kernel Decision Theorem)**:
If `W` lies in `ker A_L` (`L`-intertwining) and is not a real scalar multiple of `T₀` at vertex
`r`, while `q((T₀ + t W)_r)` remains real and propagates identically along `t > 0` small, then
normalizing `(T₀ + t₀ W)` produces an inequivalent compatible witness `T₂ ≠ ±T₀`. -/
theorem i9_three_way_kernel_decision {n : ℕ} (edges : List (PairEdge n))
    (r : Fin n) (T₀ W : Fin n → Traceless2C)
    (hT₀ : IsCompatibleTuple edges T₀)
    (hW_eq : ∀ t : ℝ, ∀ e ∈ edges, Intertwines (fun f => (T₀ f).addSmul (t : ℂ) (W f)) e)
    (hind : ¬ ∃ c : ℝ, W r = (T₀ r).smul (c : ℂ))
    (hreal_q : ∀ t : ℝ, ((T₀ r).addSmul (t : ℂ) (W r)).q.im = 0)
    (hpropagate : ∀ t : ℝ,
      0 < ((T₀ r).addSmul (t : ℂ) (W r)).q.re →
      ∀ f : Fin n, ((T₀ f).addSmul (t : ℂ) (W f)).q = ((T₀ r).addSmul (t : ℂ) (W r)).q) :
    ∃ T₂ : Fin n → Traceless2C,
      IsCompatibleTuple edges T₂ ∧ T₂ ≠ T₀ ∧ T₂ ≠ negTuple T₀ := by
  let w0 : Traceless2C := W r
  let v0 : Traceless2C := T₀ r
  let bcoef : ℝ := (2 * v0.p * w0.p + v0.b * w0.c + w0.b * v0.c).re
  let ccoef : ℝ := w0.q.re
  let t0 : ℝ := 1 / (2 * (1 + |bcoef| + |ccoef|))
  have hden_pos : 0 < 2 * (1 + |bcoef| + |ccoef|) := by positivity
  have ht0_pos : 0 < t0 := div_pos zero_lt_one hden_pos
  have ht0_le_half : t0 ≤ 1 / 2 := by
    have h1 : 1 ≤ 1 + |bcoef| + |ccoef| := by linarith [abs_nonneg bcoef, abs_nonneg ccoef]
    unfold t0
    rw [div_le_iff₀ hden_pos]
    linarith
  have hq_poly : ∀ t : ℝ,
      ((T₀ r).addSmul (t : ℂ) (W r)).q.re = 1 + bcoef * t + ccoef * t ^ 2 := by
    intro t
    have hq1re : v0.q.re = 1 := by
      change (T₀ r).q.re = 1
      rw [hT₀.1 r, Complex.one_re]
    have hexpand : (v0.addSmul (t : ℂ) w0).q =
        v0.q + (t : ℂ) * (2 * v0.p * w0.p + v0.b * w0.c + w0.b * v0.c) +
        ((t ^ 2 : ℝ) : ℂ) * w0.q := by
      unfold Traceless2C.addSmul Traceless2C.q
      push_cast
      ring
    change (v0.addSmul (t : ℂ) w0).q.re = 1 + bcoef * t + ccoef * t ^ 2
    rw [hexpand]
    simp only [Complex.add_re, Complex.re_ofReal_mul]
    dsimp only [bcoef, ccoef]
    rw [hq1re]
    ring
  have hq_pos : 0 < ((T₀ r).addSmul (t0 : ℂ) (W r)).q.re := by
    rw [hq_poly t0]
    have hbt : -(|bcoef| * t0) ≤ bcoef * t0 := by
      have := neg_abs_le (bcoef * t0)
      rwa [abs_mul, abs_of_pos ht0_pos] at this
    have hct : -(|ccoef| * t0 ^ 2) ≤ ccoef * t0 ^ 2 := by
      have := neg_abs_le (ccoef * t0 ^ 2)
      rwa [abs_mul, abs_of_nonneg (sq_nonneg t0)] at this
    have hquad : |ccoef| * t0 ^ 2 ≤ |ccoef| * t0 := by
      have htsq : t0 ^ 2 ≤ t0 := by nlinarith [ht0_pos, ht0_le_half]
      exact mul_le_mul_of_nonneg_left htsq (abs_nonneg ccoef)
    have hsum_le : (|bcoef| + |ccoef|) * t0 ≤ 1 / 2 := by
      have hle : |bcoef| + |ccoef| ≤ 1 + |bcoef| + |ccoef| := by linarith
      calc
        (|bcoef| + |ccoef|) * t0 = (|bcoef| + |ccoef|) / (2 * (1 + |bcoef| + |ccoef|)) := by
          simp only [t0]; ring
        _ ≤ (1 + |bcoef| + |ccoef|) / (2 * (1 + |bcoef| + |ccoef|)) :=
          div_le_div_of_nonneg_right hle (le_of_lt hden_pos)
        _ = 1 / 2 := by field_simp [(by positivity : 1 + |bcoef| + |ccoef| ≠ 0)]
    linarith
  let U : Fin n → Traceless2C := fun f => (T₀ f).addSmul (t0 : ℂ) (W f)
  let s : ℝ := Real.sqrt (U r).q.re
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hq_pos
  let T₂ : Fin n → Traceless2C := fun f => (U f).smul ((1 / s : ℝ) : ℂ)
  refine ⟨T₂, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro f
    rw [traceless2C_q_smul, hpropagate t0 hq_pos f]
    have hq_eq : (U r).q = ((U r).q.re : ℂ) :=
      Complex.ext rfl (by simp only [Complex.ofReal_im]; exact hreal_q t0)
    rw [hq_eq]
    apply Complex.ext
    · simp only [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, Complex.one_re]
      have hs2 : s * s = (U r).q.re := Real.mul_self_sqrt hq_pos.le
      change (1 / s) * (1 / s) * (U r).q.re = 1
      rw [← hs2]
      field_simp [hs_pos.ne']
    · simp only [sq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        Complex.one_im]
      ring
  · intro e he
    have hint := hW_eq t0 e he
    unfold Intertwines at hint ⊢
    rw [mat2C_eq_iff] at hint ⊢
    rcases hint with ⟨h00, h01, h10, h11⟩
    unfold T₂ U Traceless2C.smul
    unfold cMatMul adjoint2C Traceless2C.toMat mat2C at h00 h01 h10 h11 ⊢
    simp only [Fin.sum_univ_two, Fin.isValue, map_mul, map_neg, Complex.conj_ofReal]
      at h00 h01 h10 h11 ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination ((1 / s : ℝ) : ℂ) * h00
    · linear_combination ((1 / s : ℝ) : ℂ) * h01
    · linear_combination ((1 / s : ℝ) : ℂ) * h10
    · linear_combination ((1 / s : ℝ) : ℂ) * h11
  · intro hEq
    have hr := congrFun hEq r
    apply hind
    refine ⟨(s - 1) / t0, ?_⟩
    have hp := congrArg Traceless2C.p hr
    have hb := congrArg Traceless2C.b hr
    have hc := congrArg Traceless2C.c hr
    unfold T₂ U Traceless2C.smul Traceless2C.addSmul at hp hb hc
    dsimp only [v0, w0] at *
    unfold Traceless2C.smul
    ext
    · have hmul : (T₀ r).p + (t0 : ℂ) * (W r).p = (s : ℂ) * (T₀ r).p := by
        calc
          (T₀ r).p + (t0 : ℂ) * (W r).p =
              (s : ℂ) * (((1 / s : ℝ) : ℂ) * ((T₀ r).p + (t0 : ℂ) * (W r).p)) := by
            push_cast; field_simp [hs_pos.ne']
          _ = (s : ℂ) * (T₀ r).p := by rw [hp]
      push_cast; field_simp [ht0_pos.ne']; linear_combination hmul
    · have hmul : (T₀ r).b + (t0 : ℂ) * (W r).b = (s : ℂ) * (T₀ r).b := by
        calc
          (T₀ r).b + (t0 : ℂ) * (W r).b =
              (s : ℂ) * (((1 / s : ℝ) : ℂ) * ((T₀ r).b + (t0 : ℂ) * (W r).b)) := by
            push_cast; field_simp [hs_pos.ne']
          _ = (s : ℂ) * (T₀ r).b := by rw [hb]
      push_cast; field_simp [ht0_pos.ne']; linear_combination hmul
    · have hmul : (T₀ r).c + (t0 : ℂ) * (W r).c = (s : ℂ) * (T₀ r).c := by
        calc
          (T₀ r).c + (t0 : ℂ) * (W r).c =
              (s : ℂ) * (((1 / s : ℝ) : ℂ) * ((T₀ r).c + (t0 : ℂ) * (W r).c)) := by
            push_cast; field_simp [hs_pos.ne']
          _ = (s : ℂ) * (T₀ r).c := by rw [hc]
      push_cast; field_simp [ht0_pos.ne']; linear_combination hmul
  · intro hEq
    have hr := congrFun hEq r
    apply hind
    refine ⟨(-s - 1) / t0, ?_⟩
    have hp := congrArg Traceless2C.p hr
    have hb := congrArg Traceless2C.b hr
    have hc := congrArg Traceless2C.c hr
    unfold T₂ U negTuple Traceless2C.neg Traceless2C.smul Traceless2C.addSmul at hp hb hc
    dsimp only [v0, w0] at *
    unfold Traceless2C.smul
    ext
    · have hmul : (T₀ r).p + (t0 : ℂ) * (W r).p = -(s : ℂ) * (T₀ r).p := by
        calc
          (T₀ r).p + (t0 : ℂ) * (W r).p =
              (s : ℂ) * (((1 / s : ℝ) : ℂ) * ((T₀ r).p + (t0 : ℂ) * (W r).p)) := by
            push_cast; field_simp [hs_pos.ne']
          _ = (s : ℂ) * -(T₀ r).p := by rw [hp]
          _ = -(s : ℂ) * (T₀ r).p := by ring
      push_cast; field_simp [ht0_pos.ne']; linear_combination hmul
    · have hmul : (T₀ r).b + (t0 : ℂ) * (W r).b = -(s : ℂ) * (T₀ r).b := by
        calc
          (T₀ r).b + (t0 : ℂ) * (W r).b =
              (s : ℂ) * (((1 / s : ℝ) : ℂ) * ((T₀ r).b + (t0 : ℂ) * (W r).b)) := by
            push_cast; field_simp [hs_pos.ne']
          _ = (s : ℂ) * -(T₀ r).b := by rw [hb]
          _ = -(s : ℂ) * (T₀ r).b := by ring
      push_cast; field_simp [ht0_pos.ne']; linear_combination hmul
    · have hmul : (T₀ r).c + (t0 : ℂ) * (W r).c = -(s : ℂ) * (T₀ r).c := by
        calc
          (T₀ r).c + (t0 : ℂ) * (W r).c =
              (s : ℂ) * (((1 / s : ℝ) : ℂ) * ((T₀ r).c + (t0 : ℂ) * (W r).c)) := by
            push_cast; field_simp [hs_pos.ne']
          _ = (s : ℂ) * -(T₀ r).c := by rw [hc]
          _ = -(s : ℂ) * (T₀ r).c := by ring
      push_cast; field_simp [ht0_pos.ne']; linear_combination hmul

/-- **Claim I9 (Equation 47, Odd-Cycle Real-Skew Obstruction)**: The 3-vertex system
`L₀₁ = I, L₀₂ = I, L₁₂ = (1, i; i, -1)` has a 1-dimensional real skew kernel yet admits no
compatible normalized tuple because `q(T₀) = -(b.re)^2 ≤ 0` everywhere on the kernel. -/
theorem i9_odd_cycle_skew_obstruction :
    let L₁₂ : Fin 2 → Fin 2 → ℂ := mat2C 1 Complex.I Complex.I (-1)
    let edges : List (PairEdge 3) := [⟨0, 1, id2C⟩, ⟨0, 2, id2C⟩, ⟨1, 2, L₁₂⟩]
    (∃ T : Fin 3 → Traceless2C, (∀ f, T f ≠ ⟨0, 0, 0⟩) ∧ ∀ e ∈ edges, Intertwines T e) ∧
    (∀ T : Fin 3 → Traceless2C, (∀ e ∈ edges, Intertwines T e) →
      (T 0).q.im = 0 ∧ (T 0).q.re ≤ 0) ∧
    ¬ ∃ T : Fin 3 → Traceless2C, IsCompatibleTuple edges T := by
  intro L₁₂ edges
  refine ⟨?_, ?_, ?_⟩
  · let Tw : Fin 3 → Traceless2C := fun f =>
      match f.1 with | 0 => ⟨0, 1, -1⟩ | _ => ⟨0, -1, 1⟩
    refine ⟨Tw, ?_, ?_⟩
    · intro f h
      rcases f with ⟨_ | _ | _ | k, hk⟩
      · exact one_ne_zero (congrArg Traceless2C.b h)
      · exact one_ne_zero (congrArg Traceless2C.c h)
      · exact one_ne_zero (congrArg Traceless2C.c h)
      · omega
    · have hTw0 : Tw 0 = ⟨0, 1, -1⟩ := rfl
      have hTw1 : Tw 1 = ⟨0, -1, 1⟩ := rfl
      have hTw2 : Tw 2 = ⟨0, -1, 1⟩ := rfl
      intro e he
      simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · unfold id2C
        rw [intertwines_mat2C_iff, hTw0, hTw1]
        simp only [map_neg, map_one, map_zero]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
      · unfold id2C
        rw [intertwines_mat2C_iff, hTw0, hTw2]
        simp only [map_neg, map_one, map_zero]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
      · dsimp only [L₁₂]
        rw [intertwines_mat2C_iff, hTw1, hTw2]
        simp only [map_neg, map_one, map_zero]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · intro T hcomp
    have h01 : Intertwines T ⟨0, 1, id2C⟩ := hcomp _ (by simp [edges])
    have h02 : Intertwines T ⟨0, 2, id2C⟩ := hcomp _ (by simp [edges])
    have h12 : Intertwines T ⟨1, 2, L₁₂⟩ := hcomp _ (by simp [edges])
    unfold Intertwines at h01 h02 h12
    rw [mat2C_eq_iff] at h01 h02 h12
    unfold cMatMul adjoint2C id2C Traceless2C.toMat mat2C at h01 h02
    dsimp only [L₁₂] at h12
    unfold cMatMul adjoint2C Traceless2C.toMat mat2C at h12
    simp only [Fin.sum_univ_two, Fin.isValue, mul_one, mul_zero, one_mul, zero_mul, add_zero,
      zero_add] at h01 h02
    simp only [Fin.sum_univ_two, Fin.isValue] at h12
    have hss : ∀ z : ℂ, starRingEnd ℂ (starRingEnd ℂ z) = z := fun z =>
      Complex.ext (by simp) (by simp)
    have hp1 : (T 1).p = starRingEnd ℂ (T 0).p := by
      have hp0c := congrArg (starRingEnd ℂ) h01.1
      rw [hss] at hp0c; exact hp0c.symm
    have hc1 : (T 1).c = starRingEnd ℂ (T 0).b := by
      have hb0c := congrArg (starRingEnd ℂ) h01.2.1
      rw [hss] at hb0c; exact hb0c.symm
    have hb1 : (T 1).b = starRingEnd ℂ (T 0).c := by
      have hc0c := congrArg (starRingEnd ℂ) h01.2.2.1
      rw [hss] at hc0c; exact hc0c.symm
    have hp2 : (T 2).p = starRingEnd ℂ (T 0).p := by
      have hp0c := congrArg (starRingEnd ℂ) h02.1
      rw [hss] at hp0c; exact hp0c.symm
    have hc2 : (T 2).c = starRingEnd ℂ (T 0).b := by
      have hb0c := congrArg (starRingEnd ℂ) h02.2.1
      rw [hss] at hb0c; exact hb0c.symm
    have hb2 : (T 2).b = starRingEnd ℂ (T 0).c := by
      have hc0c := congrArg (starRingEnd ℂ) h02.2.2.1
      rw [hss] at hc0c; exact hc0c.symm
    rcases h12 with ⟨e00, e01, e10, e11⟩
    simp only [hp1, hb1, hc1, hp2, hb2, hc2, hss] at e00 e01 e10 e11
    have e00re := congrArg Complex.re e00
    have e00im := congrArg Complex.im e00
    have e01re := congrArg Complex.re e01
    have e01im := congrArg Complex.im e01
    have e10re := congrArg Complex.re e10
    have e10im := congrArg Complex.im e10
    have e11re := congrArg Complex.re e11
    have e11im := congrArg Complex.im e11
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      at e00re e00im e01re e01im e10re e10im e11re e11im
    have hp_zero : (T 0).p = 0 := by
      apply Complex.ext
      · simp only [Complex.zero_re]; linarith
      · simp only [Complex.zero_im]; linarith
    have hbc : (T 0).c = -(T 0).b := by
      apply Complex.ext
      · simp only [Complex.neg_re]; linarith
      · simp only [Complex.neg_im]; linarith
    have hb_im : (T 0).b.im = 0 := by linarith
    have hq_final : (T 0).q = -(((T 0).b.re : ℂ) ^ 2) := by
      unfold Traceless2C.q
      rw [hp_zero, hbc]
      have hb_real : (T 0).b = ((T 0).b.re : ℂ) := Complex.ext rfl (by simp [hb_im])
      rw [hb_real, Complex.ofReal_re]
      ring
    rw [hq_final]
    refine ⟨?_, ?_⟩
    · simp only [sq, Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero]
      ring
    · simp only [sq, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      nlinarith [sq_nonneg (T 0).b.re]
  · rintro ⟨T, hq, hcomp⟩
    have h01 : Intertwines T ⟨0, 1, id2C⟩ := hcomp _ (by simp [edges])
    have h02 : Intertwines T ⟨0, 2, id2C⟩ := hcomp _ (by simp [edges])
    have h12 : Intertwines T ⟨1, 2, L₁₂⟩ := hcomp _ (by simp [edges])
    unfold Intertwines at h01 h02 h12
    rw [mat2C_eq_iff] at h01 h02 h12
    unfold cMatMul adjoint2C id2C Traceless2C.toMat mat2C at h01 h02
    dsimp only [L₁₂] at h12
    unfold cMatMul adjoint2C Traceless2C.toMat mat2C at h12
    simp only [Fin.sum_univ_two, Fin.isValue, mul_one, mul_zero, one_mul, zero_mul, add_zero,
      zero_add] at h01 h02
    simp only [Fin.sum_univ_two, Fin.isValue] at h12
    have hss : ∀ z : ℂ, starRingEnd ℂ (starRingEnd ℂ z) = z := fun z =>
      Complex.ext (by simp) (by simp)
    have hp1 : (T 1).p = starRingEnd ℂ (T 0).p := by
      have hp0c := congrArg (starRingEnd ℂ) h01.1
      rw [hss] at hp0c; exact hp0c.symm
    have hc1 : (T 1).c = starRingEnd ℂ (T 0).b := by
      have hb0c := congrArg (starRingEnd ℂ) h01.2.1
      rw [hss] at hb0c; exact hb0c.symm
    have hb1 : (T 1).b = starRingEnd ℂ (T 0).c := by
      have hc0c := congrArg (starRingEnd ℂ) h01.2.2.1
      rw [hss] at hc0c; exact hc0c.symm
    have hp2 : (T 2).p = starRingEnd ℂ (T 0).p := by
      have hp0c := congrArg (starRingEnd ℂ) h02.1
      rw [hss] at hp0c; exact hp0c.symm
    have hc2 : (T 2).c = starRingEnd ℂ (T 0).b := by
      have hb0c := congrArg (starRingEnd ℂ) h02.2.1
      rw [hss] at hb0c; exact hb0c.symm
    have hb2 : (T 2).b = starRingEnd ℂ (T 0).c := by
      have hc0c := congrArg (starRingEnd ℂ) h02.2.2.1
      rw [hss] at hc0c; exact hc0c.symm
    rcases h12 with ⟨e00, e01, e10, e11⟩
    simp only [hp1, hb1, hc1, hp2, hb2, hc2, hss] at e00 e01 e10 e11
    have e00re := congrArg Complex.re e00
    have e00im := congrArg Complex.im e00
    have e01re := congrArg Complex.re e01
    have e01im := congrArg Complex.im e01
    have e10re := congrArg Complex.re e10
    have e10im := congrArg Complex.im e10
    have e11re := congrArg Complex.re e11
    have e11im := congrArg Complex.im e11
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      at e00re e00im e01re e01im e10re e10im e11re e11im
    have hp_zero : (T 0).p = 0 := by
      apply Complex.ext
      · simp only [Complex.zero_re]; linarith
      · simp only [Complex.zero_im]; linarith
    have hbc : (T 0).c = -(T 0).b := by
      apply Complex.ext
      · simp only [Complex.neg_re]; linarith
      · simp only [Complex.neg_im]; linarith
    have hb_im : (T 0).b.im = 0 := by linarith
    have hq0 := congrArg Complex.re (hq 0)
    unfold Traceless2C.q at hq0
    rw [hp_zero, hbc] at hq0
    simp only [sq, zero_mul, zero_add, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.one_re, hb_im, mul_zero, sub_zero] at hq0
    nlinarith [sq_nonneg (T 0).b.re]

/-- **Claim I9 (Jordan Nilpotent Obstruction)**: On the 4-cycle `L₀₁ = L₁₂ = L₂₃ = I`,
`L₀₃ = (1, 1; 0, 1)`, there is a nonzero kernel direction yet `q(T₀) = 0` everywhere, so no
compatible normalization exists. -/
theorem i9_jordan_nilpotent_obstruction :
    let Jmat : Fin 2 → Fin 2 → ℂ := mat2C 1 1 0 1
    let edges : List (PairEdge 4) :=
      [⟨0, 1, id2C⟩, ⟨1, 2, id2C⟩, ⟨2, 3, id2C⟩, ⟨0, 3, Jmat⟩]
    (∃ T : Fin 4 → Traceless2C, (∀ f, T f ≠ ⟨0, 0, 0⟩) ∧ ∀ e ∈ edges, Intertwines T e) ∧
    ¬ ∃ T : Fin 4 → Traceless2C, IsCompatibleTuple edges T := by
  intro Jmat edges
  refine ⟨?_, ?_⟩
  · let Tw : Fin 4 → Traceless2C := fun f =>
      match f.1 with
      | 0 => ⟨0, 1, 0⟩
      | 1 => ⟨0, 0, 1⟩
      | 2 => ⟨0, 1, 0⟩
      | _ => ⟨0, 0, 1⟩
    refine ⟨Tw, ?_, ?_⟩
    · intro f h
      rcases f with ⟨_ | _ | _ | _ | k, hk⟩
      · exact one_ne_zero (congrArg Traceless2C.b h)
      · exact one_ne_zero (congrArg Traceless2C.c h)
      · exact one_ne_zero (congrArg Traceless2C.b h)
      · exact one_ne_zero (congrArg Traceless2C.c h)
      · omega
    · have hTw0 : Tw 0 = ⟨0, 1, 0⟩ := rfl
      have hTw1 : Tw 1 = ⟨0, 0, 1⟩ := rfl
      have hTw2 : Tw 2 = ⟨0, 1, 0⟩ := rfl
      have hTw3 : Tw 3 = ⟨0, 0, 1⟩ := rfl
      intro e he
      simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · unfold id2C
        rw [intertwines_mat2C_iff, hTw0, hTw1]
        simp only [map_one, map_zero]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
      · unfold id2C
        rw [intertwines_mat2C_iff, hTw1, hTw2]
        simp only [map_one, map_zero]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
      · unfold id2C
        rw [intertwines_mat2C_iff, hTw2, hTw3]
        simp only [map_one, map_zero]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
      · dsimp only [Jmat]
        rw [intertwines_mat2C_iff, hTw0, hTw3]
        simp only [map_one, map_zero]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · rintro ⟨T, hq, hcomp⟩
    have h01 : Intertwines T ⟨0, 1, id2C⟩ := hcomp _ (by simp [edges])
    have h12 : Intertwines T ⟨1, 2, id2C⟩ := hcomp _ (by simp [edges])
    have h23 : Intertwines T ⟨2, 3, id2C⟩ := hcomp _ (by simp [edges])
    have h03 : Intertwines T ⟨0, 3, Jmat⟩ := hcomp _ (by simp [edges])
    have hss : ∀ z : ℂ, starRingEnd ℂ (starRingEnd ℂ z) = z := fun z =>
      Complex.ext (by simp) (by simp)
    have extract_id : ∀ f g, Intertwines T ⟨f, g, id2C⟩ →
        (T g).p = starRingEnd ℂ (T f).p ∧
        (T g).b = starRingEnd ℂ (T f).c ∧
        (T g).c = starRingEnd ℂ (T f).b := by
      intro f g h
      unfold Intertwines at h
      rw [mat2C_eq_iff] at h
      unfold cMatMul adjoint2C id2C Traceless2C.toMat mat2C at h
      simp only [Fin.sum_univ_two, Fin.isValue, mul_one, mul_zero, one_mul, zero_mul, add_zero,
        zero_add] at h
      refine ⟨?_, ?_, ?_⟩
      · have := congrArg (starRingEnd ℂ) h.1; rw [hss] at this; exact this.symm
      · have := congrArg (starRingEnd ℂ) h.2.2.1; rw [hss] at this; exact this.symm
      · have := congrArg (starRingEnd ℂ) h.2.1; rw [hss] at this; exact this.symm
    obtain ⟨hp1, hb1, hc1⟩ := extract_id 0 1 h01
    obtain ⟨hp2, hb2, hc2⟩ := extract_id 1 2 h12
    obtain ⟨hp3, hb3, hc3⟩ := extract_id 2 3 h23
    have hp3' : (T 3).p = starRingEnd ℂ (T 0).p := by rw [hp3, hp2, hp1, hss]
    have hb3' : (T 3).b = starRingEnd ℂ (T 0).c := by rw [hb3, hc2, hb1, hss]
    have hc3' : (T 3).c = starRingEnd ℂ (T 0).b := by rw [hc3, hb2, hc1, hss]
    unfold Intertwines at h03
    rw [mat2C_eq_iff] at h03
    dsimp only [Jmat] at h03
    unfold cMatMul adjoint2C Traceless2C.toMat mat2C at h03
    simp only [Fin.sum_univ_two, Fin.isValue] at h03
    rcases h03 with ⟨e00, e01, _, _⟩
    simp only [hp3', hb3', hc3', map_neg, hss] at e00 e01
    have hc_zero : (T 0).c = 0 := by linear_combination -e00
    have hp_zero : (T 0).p = 0 := by
      have h2p : 2 * (T 0).p = 0 := by linear_combination e01
      exact (mul_eq_zero.mp h2p).resolve_left (by norm_num)
    have hq0 := hq 0
    unfold Traceless2C.q at hq0
    rw [hp_zero, hc_zero] at hq0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero] at hq0
    exact zero_ne_one hq0

end ClaimI9

/-! ## Section 3: Claim I10 — Sharp Design Identifiability & Measured Certificates -/

section ClaimI10

/-- Unpowered observation design specifying CAF edge slots and 4th-order block tuples. -/
structure MomentDesign (n : ℕ) where
  cafEdges : List (Fin n × Fin n)
  fourthTuples : List (Fin n × Fin n × Fin n × Fin n)

/-- Possible-contact adjacency induced by `MomentDesign`: off-diagonal CAF edges and
cross-sign pairs of 4th-order tuples. -/
def PossibleAdjacent {n : ℕ} (D : MomentDesign n) (u v : Fin n) : Prop :=
  (u ≠ v ∧ ((u, v) ∈ D.cafEdges ∨ (v, u) ∈ D.cafEdges)) ∨
  (u ≠ v ∧ ∃ a b c d : Fin n, (a, b, c, d) ∈ D.fourthTuples ∧
    (((u = a ∨ u = b) ∧ (v = c ∨ v = d)) ∨ ((v = a ∨ v = b) ∧ (u = c ∨ u = d))))

/-- Design partition split witnessing disconnection in the possible-contact graph. -/
def HasPartitionSplit {n : ℕ} (D : MomentDesign n) (S : Fin n → Bool) : Prop :=
  (∃ u : Fin n, S u = true) ∧ (∃ v : Fin n, S v = false) ∧
    (∀ u v : Fin n, PossibleAdjacent D u v → S u = S v)

/-- Realization of a `MomentDesign` by pair-slice edges. -/
def DesignPairRealization {n : ℕ} (D : MomentDesign n) (edges : List (PairEdge n)) : Prop :=
  ∀ e ∈ edges,
    ((e.src, e.dst) ∈ D.cafEdges ∨ (e.dst, e.src) ∈ D.cafEdges) ∨
    (∃ a b c d : Fin n, (a, b, c, d) ∈ D.fourthTuples ∧
      ((e.src = a ∨ e.src = b) ∧ (e.dst = c ∨ e.dst = d) ∨
       (e.dst = a ∨ e.dst = b) ∧ (e.src = c ∨ e.src = d)))

/-- **Claim I10 (Disconnection Implies Ambiguity)**: If the possible-contact graph is
disconnected, every compatible population admits a nontrivial componentwise exchange. -/
theorem i10_disconnected_always_ambiguous {n : ℕ} (D : MomentDesign n)
    (edges : List (PairEdge n)) (hreal : DesignPairRealization D edges)
    (S : Fin n → Bool) (hsplit : HasPartitionSplit D S)
    (T : Fin n → Traceless2C) (hcomp : IsCompatibleTuple edges T) :
    ∃ T' : Fin n → Traceless2C,
      IsCompatibleTuple edges T' ∧ T' ≠ T ∧ T' ≠ negTuple T := by
  let T' : Fin n → Traceless2C := fun f => if S f then (T f).neg else T f
  refine ⟨T', ⟨?_, ?_⟩, ?_, ?_⟩
  · intro f
    by_cases hf : S f = true
    · have hite : T' f = (T f).neg := by simp [T', hf]
      rw [hite, traceless2C_q_neg]
      exact hcomp.1 f
    · have hf' : S f = false := Bool.eq_false_iff.mpr hf
      have hite : T' f = T f := by simp [T', hf']
      rw [hite]
      exact hcomp.1 f
  · intro e he
    by_cases hne : e.src = e.dst
    · have h1 := hcomp.2 e he
      unfold Intertwines at h1 ⊢
      by_cases hs : S e.src = true
      · have hd : S e.dst = true := hne ▸ hs
        have hite1 : T' e.src = (T e.src).neg := by simp [T', hs]
        have hite2 : T' e.dst = (T e.dst).neg := by simp [T', hd]
        rw [hite1, hite2]
        rw [mat2C_eq_iff] at h1 ⊢
        unfold Traceless2C.neg
        unfold cMatMul adjoint2C Traceless2C.toMat mat2C at h1 ⊢
        simp only [Fin.sum_univ_two, Fin.isValue, map_neg] at h1 ⊢
        refine ⟨?_, ?_, ?_, ?_⟩
        · linear_combination -h1.1
        · linear_combination -h1.2.1
        · linear_combination -h1.2.2.1
        · linear_combination -h1.2.2.2
      · have hs' : S e.src = false := Bool.eq_false_iff.mpr hs
        have hd' : S e.dst = false := hne ▸ hs'
        have hite1 : T' e.src = T e.src := by simp [T', hs']
        have hite2 : T' e.dst = T e.dst := by simp [T', hd']
        rw [hite1, hite2]
        exact h1
    · have hadj : PossibleAdjacent D e.src e.dst := by
        rcases hreal e he with hcaf | ⟨a, b, c, d, hmem, hslots⟩
        · left; exact ⟨hne, hcaf⟩
        · right; exact ⟨hne, a, b, c, d, hmem, hslots⟩
      have hsame := hsplit.2.2 e.src e.dst hadj
      have h1 := hcomp.2 e he
      unfold Intertwines at h1 ⊢
      by_cases hs : S e.src = true
      · have hd : S e.dst = true := hsame ▸ hs
        have hite1 : T' e.src = (T e.src).neg := by simp [T', hs]
        have hite2 : T' e.dst = (T e.dst).neg := by simp [T', hd]
        rw [hite1, hite2]
        rw [mat2C_eq_iff] at h1 ⊢
        unfold Traceless2C.neg
        unfold cMatMul adjoint2C Traceless2C.toMat mat2C at h1 ⊢
        simp only [Fin.sum_univ_two, Fin.isValue, map_neg] at h1 ⊢
        refine ⟨?_, ?_, ?_, ?_⟩
        · linear_combination -h1.1
        · linear_combination -h1.2.1
        · linear_combination -h1.2.2.1
        · linear_combination -h1.2.2.2
      · have hs' : S e.src = false := Bool.eq_false_iff.mpr hs
        have hd' : S e.dst = false := hsame ▸ hs'
        have hite1 : T' e.src = T e.src := by simp [T', hs']
        have hite2 : T' e.dst = T e.dst := by simp [T', hd']
        rw [hite1, hite2]
        exact h1
  · intro hEq
    obtain ⟨u, hu⟩ := hsplit.1
    have hTu := congrFun hEq u
    have hite : T' u = (T u).neg := by simp [T', hu]
    rw [hite] at hTu
    have hp := congrArg Traceless2C.p hTu
    have hb := congrArg Traceless2C.b hTu
    unfold Traceless2C.neg at hp hb
    have hp0 : (T u).p = 0 := by
      have : 2 * (T u).p = 0 := by linear_combination -hp
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hb0 : (T u).b = 0 := by
      have : 2 * (T u).b = 0 := by linear_combination -hb
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hq := hcomp.1 u
    unfold Traceless2C.q at hq
    rw [hp0, hb0] at hq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      add_zero] at hq
    exact zero_ne_one hq
  · intro hEq
    obtain ⟨v, hv⟩ := hsplit.2.1
    have hTv := congrFun hEq v
    have hite : T' v = T v := by simp [T', hv]
    rw [hite] at hTv
    unfold negTuple at hTv
    have hp := congrArg Traceless2C.p hTv
    have hb := congrArg Traceless2C.b hTv
    unfold Traceless2C.neg at hp hb
    have hp0 : (T v).p = 0 := by
      have : 2 * (T v).p = 0 := by linear_combination hp
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hb0 : (T v).b = 0 := by
      have : 2 * (T v).b = 0 := by linear_combination hb
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hq := hcomp.1 v
    unfold Traceless2C.q at hq
    rw [hp0, hb0] at hq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      add_zero] at hq
    exact zero_ne_one hq

/-- Rooted invertible forest edge data for proving CAF-tree ambiguity. -/
structure CAFTreeNode (n : ℕ) where
  depth : ℕ
  parent : Option (Fin n)
  edgeMat : Fin 2 → Fin 2 → ℂ
  hdet : det2C edgeMat ≠ 0

/-- A valid rooted forest assignment: every edge connects a child to its parent of strictly
smaller depth, with invertible edge block. -/
def ValidCAFTree {n : ℕ} (tree : Fin n → CAFTreeNode n) (edges : List (PairEdge n)) : Prop :=
  (∀ f p, (tree f).parent = some p → (tree p).depth < (tree f).depth) ∧
  (∀ e ∈ edges,
    ((tree e.dst).parent = some e.src ∧ e.mat = (tree e.dst).edgeMat) ∨
    ((tree e.src).parent = some e.dst ∧ e.mat = adjoint2C (tree e.src).edgeMat))

/-- Propagate a root `Traceless2C` along a tree link `T_p * L = L * T_cᴴ`. -/
noncomputable def propagateChild (L : Fin 2 → Fin 2 → ℂ) (Tp : Traceless2C) : Traceless2C :=
  let d := det2C L
  let M := cMatMul (adjugate2C L) (cMatMul Tp.toMat L)
  ⟨starRingEnd ℂ (M 0 0 / d), starRingEnd ℂ (M 1 0 / d), starRingEnd ℂ (M 0 1 / d)⟩

lemma propagateChild_intertwines_and_q (L : Fin 2 → Fin 2 → ℂ) (hdet : det2C L ≠ 0)
    (Tp : Traceless2C) (hq : Tp.q = 1) :
    (cMatMul Tp.toMat L = cMatMul L (adjoint2C (propagateChild L Tp).toMat)) ∧
    (propagateChild L Tp).q = 1 := by
  let d := det2C L
  let M := cMatMul (adjugate2C L) (cMatMul Tp.toMat L)
  have htr : M 0 0 + M 1 1 = 0 := by
    dsimp only [M]
    unfold cMatMul adjugate2C Traceless2C.toMat mat2C
    simp only [Fin.sum_univ_two, Fin.isValue]
    ring
  have hM11 : M 1 1 = -M 0 0 := eq_neg_of_add_eq_zero_right htr
  have hadj : adjoint2C (propagateChild L Tp).toMat = fun i j => M i j / d := by
    rw [mat2C_eq_iff]
    unfold adjoint2C propagateChild Traceless2C.toMat mat2C
    have hss : ∀ z : ℂ, starRingEnd ℂ (starRingEnd ℂ z) = z := fun z =>
      Complex.ext (by simp) (by simp)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [hss]; rfl
    · simp only [hss]; rfl
    · simp only [hss]; rfl
    · simp only [map_neg, hss]; change -(M 0 0 / d) = M 1 1 / d; rw [hM11]; ring
  have hdetM : det2C M = -d ^ 2 := by
    have hdet_mul : det2C M = det2C (adjugate2C L) * (det2C Tp.toMat * det2C L) := by
      dsimp only [M]
      rw [det2C_mul, det2C_mul]
    have hdet_adj : det2C (adjugate2C L) = det2C L := by
      unfold det2C adjugate2C mat2C
      ring
    rw [hdet_adj, traceless2C_det, hq] at hdet_mul
    dsimp only [d]
    linear_combination hdet_mul
  constructor
  · rw [hadj]
    have hmul : cMatMul L (fun i j => M i j / d) =
        fun i j => (cMatMul L M i j) / d := by
      funext i j
      unfold cMatMul
      simp only [Fin.sum_univ_two, Fin.isValue]
      ring
    rw [hmul]
    have hLM : cMatMul L M = fun i j => d * cMatMul Tp.toMat L i j := by
      dsimp only [M]
      rw [← cMatMul_assoc, cMatMul_adjugate2C_right]
      funext i j
      unfold cMatMul id2C mat2C
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        (simp only [Fin.sum_univ_two, Fin.isValue]; dsimp only [d]; ring)
    rw [hLM]
    funext i j
    dsimp only [d] at *
    field_simp [hdet]
  · unfold propagateChild Traceless2C.q
    rw [← map_pow, ← map_mul, ← map_add]
    have hq_val : (M 0 0 / d) ^ 2 + (M 1 0 / d) * (M 0 1 / d) = 1 := by
      have hdm : det2C M = M 0 0 * M 1 1 - M 0 1 * M 1 0 := rfl
      rw [hM11] at hdm
      have hsq_M : M 0 0 ^ 2 + M 1 0 * M 0 1 = d ^ 2 := by
        linear_combination hdm - hdetM
      dsimp only [d] at hsq_M ⊢
      field_simp [hdet]
      exact hsq_M
    rw [hq_val, map_one]

/-- **Claim I10 (CAF Forest Ambiguity)**: On any CAF forest without 4th-order tuples, two
distinct root initializations `diag(1,-1)` and `swap(0,1;1,0)` propagate to two inequivalent
compatible normalized tuples; hence no CAF-tree design is identifiable. -/
theorem i10_tree_design_always_ambiguous {n : ℕ} (hn : 0 < n)
    (tree : Fin n → CAFTreeNode n) (edges : List (PairEdge n))
    (hvalid : ValidCAFTree tree edges) :
    ∃ T₁ T₂ : Fin n → Traceless2C,
      IsCompatibleTuple edges T₁ ∧ IsCompatibleTuple edges T₂ ∧
      T₁ ≠ T₂ ∧ T₁ ≠ negTuple T₂ := by
  let evalAt : ℕ → (Fin n → Traceless2C) → Fin n → Traceless2C :=
    Nat.rec (fun base f => base f) (fun _ rec base f =>
      match (tree f).parent with
      | none => base f
      | some p => propagateChild (tree f).edgeMat (rec base p))
  have heval_root : ∀ k base f, (tree f).parent = none → evalAt k base f = base f := by
    intro k base f hnone
    induction k with
    | zero => rfl
    | succ k _ =>
      dsimp only [evalAt]
      rw [hnone]
  have heval_stabilize : ∀ k base f, (tree f).depth ≤ k →
      evalAt (k + 1) base f = evalAt k base f := by
    intro k
    induction k with
    | zero =>
      intro base f hdep
      have hnone : (tree f).parent = none := by
        by_contra hsome
        cases hp : (tree f).parent with
        | none => exact hsome hp
        | some p =>
          have hlt := hvalid.1 f p hp
          omega
      rw [Nat.zero_add, heval_root 1 base f hnone]
      rfl
    | succ k ih =>
      intro base f hdep
      cases hp : (tree f).parent with
      | none =>
        rw [heval_root (k + 1 + 1) base f hp, heval_root (k + 1) base f hp]
      | some p =>
        have hlt := hvalid.1 f p hp
        have hp_le : (tree p).depth ≤ k := by omega
        have hstep1 : evalAt (k + 1 + 1) base f =
            propagateChild (tree f).edgeMat (evalAt (k + 1) base p) := by
          dsimp only [evalAt]
          rw [hp]
        have hstep2 : evalAt (k + 1) base f =
            propagateChild (tree f).edgeMat (evalAt k base p) := by
          dsimp only [evalAt]
          rw [hp]
        rw [hstep1, hstep2, ih base p hp_le]
  let maxD : ℕ := Finset.univ.sup (fun f => (tree f).depth)
  have hle_max : ∀ f : Fin n, (tree f).depth ≤ maxD :=
    fun f => Finset.le_sup (f := fun f => (tree f).depth) (Finset.mem_univ f)
  let build : Traceless2C → Fin n → Traceless2C :=
    fun R f => evalAt (maxD + 1) (fun _ => R) f
  have hbuild_spec : ∀ R : Traceless2C, R.q = 1 →
      IsCompatibleTuple edges (build R) := by
    intro R hRq
    have hq_all : ∀ k (f : Fin n), (evalAt k (fun _ => R) f).q = 1 := by
      intro k
      induction k with
      | zero => intro _; exact hRq
      | succ k ih =>
        intro f
        cases hp : (tree f).parent with
        | none =>
          rw [heval_root (k + 1) (fun _ => R) f hp]
          exact hRq
        | some p =>
          change (match (tree f).parent with
            | none => R
            | some q =>
                propagateChild (tree f).edgeMat (evalAt k (fun _ => R) q)).q = 1
          rw [hp]
          exact (propagateChild_intertwines_and_q (tree f).edgeMat (tree f).hdet
            (evalAt k (fun _ => R) p) (ih p)).2
    refine ⟨fun f => hq_all (maxD + 1) f, ?_⟩
    intro e he
    have hchild : ∀ f p, (tree f).parent = some p →
        build R f = propagateChild (tree f).edgeMat (build R p) := by
      intro f p hp
      have h1 : build R f = propagateChild (tree f).edgeMat (evalAt maxD (fun _ => R) p) := by
        dsimp only [build]
        change (match (tree f).parent with
          | none => R
          | some q =>
              propagateChild (tree f).edgeMat (evalAt maxD (fun _ => R) q)) = _
        rw [hp]
      rw [h1, ← heval_stabilize maxD (fun _ => R) p (hle_max p)]
    rcases hvalid.2 e he with ⟨hp, hmat⟩ | ⟨hp, hmat⟩
    · have hc := hchild e.dst e.src hp
      unfold Intertwines
      rw [hc, hmat]
      exact (propagateChild_intertwines_and_q (tree e.dst).edgeMat (tree e.dst).hdet
        (build R e.src) (hq_all (maxD + 1) e.src)).1
    · have hc := hchild e.src e.dst hp
      have hint := (propagateChild_intertwines_and_q (tree e.src).edgeMat (tree e.src).hdet
        (build R e.dst) (hq_all (maxD + 1) e.dst)).1
      unfold Intertwines
      rw [hc, hmat]
      have hadj_rev : ∀ A B C : Fin 2 → Fin 2 → ℂ,
          cMatMul A B = cMatMul B C →
          cMatMul (adjoint2C C) (adjoint2C B) = cMatMul (adjoint2C B) (adjoint2C A) := by
        intro A B C h
        funext i j
        have hji := congrFun (congrFun h j) i
        unfold cMatMul adjoint2C at hji ⊢
        simp only [Fin.sum_univ_two, Fin.isValue] at hji ⊢
        have hc_conj := congrArg (starRingEnd ℂ) hji
        simp only [map_add, map_mul] at hc_conj
        linear_combination -hc_conj
      have hss_mat : ∀ M : Fin 2 → Fin 2 → ℂ, adjoint2C (adjoint2C M) = M := by
        intro M
        funext i j
        unfold adjoint2C
        exact Complex.ext (by simp) (by simp)
      have hrev := hadj_rev _ _ _ hint
      rw [hss_mat] at hrev
      exact hrev.symm
  let R₁ : Traceless2C := ⟨1, 0, 0⟩
  let R₂ : Traceless2C := ⟨0, 1, 1⟩
  have hR₁ : R₁.q = 1 := by unfold Traceless2C.q R₁; ring
  have hR₂ : R₂.q = 1 := by unfold Traceless2C.q R₂; ring
  refine ⟨build R₁, build R₂, hbuild_spec R₁ hR₁, hbuild_spec R₂ hR₂, ?_, ?_⟩
  · have hmin : ∃ r0 : Fin n, (tree r0).parent = none := by
      have hby_d : ∀ d : ℕ, (∃ f : Fin n, (tree f).depth ≤ d) →
          ∃ r0 : Fin n, (tree r0).parent = none := by
        intro d
        induction d with
        | zero =>
          rintro ⟨f, hf⟩
          refine ⟨f, ?_⟩
          by_contra hsome
          cases hp : (tree f).parent with
          | none => exact hsome hp
          | some p =>
            have hlt := hvalid.1 f p hp
            omega
        | succ d ih =>
          rintro ⟨f, hf⟩
          cases hp : (tree f).parent with
          | none => exact ⟨f, hp⟩
          | some p =>
            have hlt := hvalid.1 f p hp
            exact ih ⟨p, by omega⟩
      exact hby_d maxD ⟨⟨0, hn⟩, hle_max ⟨0, hn⟩⟩
    obtain ⟨r0, hr0⟩ := hmin
    intro hEq
    have hr := congrFun hEq r0
    dsimp only [build] at hr
    rw [heval_root (maxD + 1) (fun _ => R₁) r0 hr0,
        heval_root (maxD + 1) (fun _ => R₂) r0 hr0] at hr
    exact one_ne_zero (congrArg Traceless2C.p hr)
  · have hmin : ∃ r0 : Fin n, (tree r0).parent = none := by
      have hby_d : ∀ d : ℕ, (∃ f : Fin n, (tree f).depth ≤ d) →
          ∃ r0 : Fin n, (tree r0).parent = none := by
        intro d
        induction d with
        | zero =>
          rintro ⟨f, hf⟩
          refine ⟨f, ?_⟩
          by_contra hsome
          cases hp : (tree f).parent with
          | none => exact hsome hp
          | some p =>
            have hlt := hvalid.1 f p hp
            omega
        | succ d ih =>
          rintro ⟨f, hf⟩
          cases hp : (tree f).parent with
          | none => exact ⟨f, hp⟩
          | some p =>
            have hlt := hvalid.1 f p hp
            exact ih ⟨p, by omega⟩
      exact hby_d maxD ⟨⟨0, hn⟩, hle_max ⟨0, hn⟩⟩
    obtain ⟨r0, hr0⟩ := hmin
    intro hEq
    have hr := congrFun hEq r0
    dsimp only [build] at hr
    unfold negTuple at hr
    rw [heval_root (maxD + 1) (fun _ => R₁) r0 hr0,
        heval_root (maxD + 1) (fun _ => R₂) r0 hr0] at hr
    have hp := congrArg Traceless2C.p hr
    unfold Traceless2C.neg at hp
    dsimp only [R₁, R₂] at hp
    norm_num at hp

/-- **Claim I10 (Cycle Identifiability & Perturbation Instability)**: On a 3-cycle
`(I, I, diag(1, 1 + i ε))` (`ε ≠ 0`), every compatible solution is `±diag(1, -1)` (identifiable
up to global exchange), whereas at `ε = 0` (`(I, I, I)`) `swap` is also compatible (ambiguous). -/
theorem i10_perturbation_breaks_ambiguity (ε : ℝ) (hε : ε ≠ 0) :
    let Dε : Fin 2 → Fin 2 → ℂ := mat2C 1 0 0 (1 + (ε : ℂ) * Complex.I)
    let edges0 : List (PairEdge 3) := [⟨0, 1, id2C⟩, ⟨0, 2, id2C⟩, ⟨1, 2, id2C⟩]
    let edgesε : List (PairEdge 3) := [⟨0, 1, id2C⟩, ⟨0, 2, id2C⟩, ⟨1, 2, Dε⟩]
    (∃ T₁ T₂ : Fin 3 → Traceless2C,
      IsCompatibleTuple edges0 T₁ ∧ IsCompatibleTuple edges0 T₂ ∧
      T₁ ≠ T₂ ∧ T₁ ≠ negTuple T₂) ∧
    IsCompatibleTuple edgesε (fun _ => ⟨1, 0, 0⟩) ∧
    (∀ T : Fin 3 → Traceless2C, IsCompatibleTuple edgesε T →
      T = (fun _ => ⟨1, 0, 0⟩) ∨ T = negTuple (fun _ => ⟨1, 0, 0⟩)) := by
  intro Dε edges0 edgesε
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun _ => ⟨1, 0, 0⟩, fun _ => ⟨0, 1, 1⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro _; unfold Traceless2C.q; ring
    · intro e he
      simp only [edges0, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;>
        · unfold id2C
          rw [intertwines_mat2C_iff]
          dsimp only
          simp only [map_one, map_zero]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    · intro _; unfold Traceless2C.q; ring
    · intro e he
      simp only [edges0, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;>
        · unfold id2C
          rw [intertwines_mat2C_iff]
          dsimp only
          simp only [map_one, map_zero]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    · intro hEq
      exact one_ne_zero (congrArg Traceless2C.p (congrFun hEq 0))
    · intro hEq
      have hp := congrArg Traceless2C.p (congrFun hEq 0)
      unfold negTuple Traceless2C.neg at hp
      norm_num at hp
  · refine ⟨fun _ => by unfold Traceless2C.q; ring, ?_⟩
    intro e he
    simp only [edgesε, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · unfold id2C
      rw [intertwines_mat2C_iff]
      dsimp only
      simp only [map_one, map_zero]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    · unfold id2C
      rw [intertwines_mat2C_iff]
      dsimp only
      simp only [map_one, map_zero]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    · dsimp only [Dε]
      rw [intertwines_mat2C_iff]
      dsimp only
      simp only [map_one, map_zero]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · intro T hcomp
    have h01 := hcomp.2 ⟨0, 1, id2C⟩ (by simp [edgesε])
    have h02 := hcomp.2 ⟨0, 2, id2C⟩ (by simp [edgesε])
    have h12 := hcomp.2 ⟨1, 2, Dε⟩ (by simp [edgesε])
    have hss : ∀ z : ℂ, starRingEnd ℂ (starRingEnd ℂ z) = z := fun z =>
      Complex.ext (by simp) (by simp)
    have extract_id : ∀ f g, Intertwines T ⟨f, g, id2C⟩ →
        (T g).p = starRingEnd ℂ (T f).p ∧
        (T g).b = starRingEnd ℂ (T f).c ∧
        (T g).c = starRingEnd ℂ (T f).b := by
      intro f g h
      unfold Intertwines at h
      rw [mat2C_eq_iff] at h
      unfold cMatMul adjoint2C id2C Traceless2C.toMat mat2C at h
      simp only [Fin.sum_univ_two, Fin.isValue, mul_one, mul_zero, one_mul, zero_mul, add_zero,
        zero_add] at h
      refine ⟨?_, ?_, ?_⟩
      · have := congrArg (starRingEnd ℂ) h.1; rw [hss] at this; exact this.symm
      · have := congrArg (starRingEnd ℂ) h.2.2.1; rw [hss] at this; exact this.symm
      · have := congrArg (starRingEnd ℂ) h.2.1; rw [hss] at this; exact this.symm
    obtain ⟨hp1, hb1, hc1⟩ := extract_id 0 1 h01
    obtain ⟨hp2, hb2, hc2⟩ := extract_id 0 2 h02
    unfold Intertwines at h12
    rw [mat2C_eq_iff] at h12
    dsimp only [Dε] at h12
    unfold cMatMul adjoint2C Traceless2C.toMat mat2C at h12
    simp only [Fin.sum_univ_two, Fin.isValue, mul_one, mul_zero, one_mul, zero_mul, add_zero,
      zero_add] at h12
    rcases h12 with ⟨_, e01, e10, _⟩
    simp only [hb1, hc1, hb2, hc2, hss] at e01 e10
    have hεI_ne : (ε : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hε) Complex.I_ne_zero
    have e01c := congrArg (starRingEnd ℂ) e01
    simp only [map_mul, map_add, map_one, Complex.conj_ofReal, Complex.conj_I, hss] at e01c
    have hc_zero : (T 0).c = 0 := by
      have hmul : (T 0).c * (2 * ((ε : ℂ) * Complex.I)) = 0 := by
        linear_combination -e01c - e10
      have h2εI : (2 : ℂ) * ((ε : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (by norm_num) hεI_ne
      exact (mul_eq_zero.mp hmul).resolve_right h2εI
    have hb_zero : (T 0).b = 0 := by
      rw [hc_zero, map_zero, zero_mul] at e01
      exact e01.symm
    have hq0 := hcomp.1 0
    unfold Traceless2C.q at hq0
    rw [hb_zero, hc_zero, mul_zero, add_zero] at hq0
    have hp_pm : (T 0).p = 1 ∨ (T 0).p = -1 := by
      have hfact : ((T 0).p - 1) * ((T 0).p + 1) = 0 := by linear_combination hq0
      rcases mul_eq_zero.mp hfact with h | h
      · left; linear_combination h
      · right; linear_combination h
    rcases hp_pm with hp_one | hp_mone
    · left
      have hT0 : T 0 = ⟨1, 0, 0⟩ := by ext <;> assumption
      have hT1 : T 1 = ⟨1, 0, 0⟩ := by
        ext
        · rw [hp1, hp_one, map_one]
        · rw [hb1, hc_zero, map_zero]
        · rw [hc1, hb_zero, map_zero]
      have hT2 : T 2 = ⟨1, 0, 0⟩ := by
        ext
        · rw [hp2, hp_one, map_one]
        · rw [hb2, hc_zero, map_zero]
        · rw [hc2, hb_zero, map_zero]
      have hfin3 : ∀ f : Fin 3, f = 0 ∨ f = 1 ∨ f = 2 := by
        intro f; rcases f with ⟨_ | _ | _ | k, hk⟩
        · left; rfl
        · right; left; rfl
        · right; right; rfl
        · omega
      funext f
      rcases hfin3 f with rfl | rfl | rfl
      · rw [hT0]
      · rw [hT1]
      · rw [hT2]
    · right
      have hT0 : T 0 = ⟨-1, 0, 0⟩ := by ext <;> assumption
      have hT1 : T 1 = ⟨-1, 0, 0⟩ := by
        ext
        · rw [hp1, hp_mone, map_neg, map_one]
        · rw [hb1, hc_zero, map_zero]
        · rw [hc1, hb_zero, map_zero]
      have hT2 : T 2 = ⟨-1, 0, 0⟩ := by
        ext
        · rw [hp2, hp_mone, map_neg, map_one]
        · rw [hb2, hc_zero, map_zero]
        · rw [hc2, hb_zero, map_zero]
      have hfin3 : ∀ f : Fin 3, f = 0 ∨ f = 1 ∨ f = 2 := by
        intro f; rcases f with ⟨_ | _ | _ | k, hk⟩
        · left; rfl
        · right; left; rfl
        · right; right; rfl
        · omega
      funext f
      rcases hfin3 f with rfl | rfl | rfl
      · rw [hT0]; ext <;> simp [negTuple, Traceless2C.neg]
      · rw [hT1]; ext <;> simp [negTuple, Traceless2C.neg]
      · rw [hT2]; ext <;> simp [negTuple, Traceless2C.neg]

/-- Stacked Frobenius norm squared `G(T) = ∑ f, ‖T_f‖_F²`. -/
def tupleFrobSq {n : ℕ} (T : Fin n → Traceless2C) : ℝ :=
  ∑ f : Fin n, (T f).frobSq

/-- Stacked residual squared `‖A_L(T)‖² = ∑ e, ‖T_src L_e - L_e T_dstᴴ‖_F²`. -/
def residualFrobSq {n : ℕ} (edges : List (PairEdge n)) (T : Fin n → Traceless2C) : ℝ :=
  (edges.map fun e =>
    frobSq2C (fun i j =>
      cMatMul (T e.src).toMat e.mat i j -
        cMatMul e.mat (adjoint2C (T e.dst).toMat) i j)).sum

/-- **Claim I10 (Perturbation Bound for `A_L`)**: If `T` intertwines `L` and the stacked
Frobenius distance between `L̂` and `L` is at most `δ`, then `‖A_{L̂}(T)‖² ≤ 4 δ² G(T)`. -/
theorem i10_perturbation_residual_bound {n : ℕ} (T : Fin n → Traceless2C)
    (edgesTrue edgesMeas : List (PairEdge n)) (δ : ℝ)
    (halign : List.Forall₂ (fun e₁ e₂ => e₁.src = e₂.src ∧ e₁.dst = e₂.dst) edgesTrue edgesMeas)
    (htrue : ∀ e ∈ edgesTrue, Intertwines T e)
    (herr : (List.zipWith (fun e₁ e₂ =>
      frobSq2C (fun i j => e₂.mat i j - e₁.mat i j)) edgesTrue edgesMeas).sum ≤ δ ^ 2) :
    residualFrobSq edgesMeas T ≤ 4 * δ ^ 2 * tupleFrobSq T := by
  have hsingle : ∀ (e₁ e₂ : PairEdge n),
      e₁.src = e₂.src → e₁.dst = e₂.dst → Intertwines T e₁ →
      frobSq2C (fun i j =>
        cMatMul (T e₂.src).toMat e₂.mat i j -
          cMatMul e₂.mat (adjoint2C (T e₂.dst).toMat) i j) ≤
      4 * frobSq2C (fun i j => e₂.mat i j - e₁.mat i j) * tupleFrobSq T := by
    intro e₁ e₂ hsrc hdst hint
    let E : Fin 2 → Fin 2 → ℂ := fun i j => e₂.mat i j - e₁.mat i j
    have hrew : (fun i j =>
        cMatMul (T e₂.src).toMat e₂.mat i j -
          cMatMul e₂.mat (adjoint2C (T e₂.dst).toMat) i j) =
        (fun i j =>
          cMatMul (T e₁.src).toMat E i j - cMatMul E (adjoint2C (T e₁.dst).toMat) i j) := by
      funext i j
      have hij := congrFun (congrFun hint i) j
      unfold cMatMul at hij ⊢
      dsimp only [E]
      rw [← hsrc, ← hdst]
      simp only [Fin.sum_univ_two, Fin.isValue] at hij ⊢
      linear_combination hij
    rw [hrew]
    have h1 := frobSq2C_sub_le (cMatMul (T e₁.src).toMat E)
      (cMatMul E (adjoint2C (T e₁.dst).toMat))
    have h2 := frobSq2C_cMatMul_le (T e₁.src).toMat E
    have h3 := frobSq2C_cMatMul_le E (adjoint2C (T e₁.dst).toMat)
    rw [frobSq2C_toMat] at h2
    rw [frobSq2C_adjoint, frobSq2C_toMat] at h3
    have hbound1 : (T e₁.src).frobSq ≤ tupleFrobSq T :=
      Finset.single_le_sum (f := fun f => (T f).frobSq)
        (fun f _ => by rw [← frobSq2C_toMat]; exact frobSq2C_nonneg _)
        (Finset.mem_univ e₁.src)
    have hbound2 : (T e₁.dst).frobSq ≤ tupleFrobSq T :=
      Finset.single_le_sum (f := fun f => (T f).frobSq)
        (fun f _ => by rw [← frobSq2C_toMat]; exact frobSq2C_nonneg _)
        (Finset.mem_univ e₁.dst)
    have hEnn : 0 ≤ frobSq2C E := frobSq2C_nonneg E
    nlinarith
  have hsum_le : ∀ (l₁ l₂ : List (PairEdge n)),
      List.Forall₂ (fun e₁ e₂ => e₁.src = e₂.src ∧ e₁.dst = e₂.dst) l₁ l₂ →
      (∀ e ∈ l₁, Intertwines T e) →
      residualFrobSq l₂ T ≤
        4 * (List.zipWith (fun e₁ e₂ =>
          frobSq2C (fun i j => e₂.mat i j - e₁.mat i j)) l₁ l₂).sum * tupleFrobSq T := by
    intro l₁ l₂ ha
    induction ha with
    | nil =>
      intro _
      unfold residualFrobSq
      simp only [List.map_nil, List.sum_nil, List.zipWith_nil_left, mul_zero, zero_mul, le_refl]
    | @cons a b l₁' l₂' hab _ ih =>
      intro hl₁
      have ha_int := hl₁ a (by simp)
      have hl₁' : ∀ e ∈ l₁', Intertwines T e := fun e he => hl₁ e (by simp [he])
      have hih := ih hl₁'
      have hhead := hsingle a b hab.1 hab.2 ha_int
      unfold residualFrobSq at hih ⊢
      simp only [List.map_cons, List.sum_cons, List.zipWith_cons_cons] at hih ⊢
      linarith
  have hres := hsum_le edgesTrue edgesMeas halign htrue
  have hG_nn : 0 ≤ tupleFrobSq T :=
    Finset.sum_nonneg (fun f _ => by rw [← frobSq2C_toMat]; exact frobSq2C_nonneg _)
  nlinarith

/-- **Claim I10 (Equation 49, Measured Incompatibility Certificate)**: If `∑ w_f ≥ 0` and the
quadratic form `‖A_{L̂}(T)‖² - 4 δ² G(T) - ∑ w_f Re(q(T_f))` is strictly positive on every
nonzero `T`, then no compatible population exists in the closed Frobenius ball of radius `δ`. -/
theorem i10_measured_incompatibility_certificate {n : ℕ} (hn : 0 < n)
    (edgesMeas : List (PairEdge n)) (δ : ℝ) (w : Fin n → ℝ)
    (_hw : 0 ≤ ∑ f : Fin n, w f)
    (hpos : ∀ T : Fin n → Traceless2C, (∃ f : Fin n, T f ≠ ⟨0, 0, 0⟩) →
      0 < residualFrobSq edgesMeas T - 4 * δ ^ 2 * tupleFrobSq T -
        ∑ f : Fin n, w f * (T f).q.re) :
    ¬ ∃ (edgesTrue : List (PairEdge n)) (T : Fin n → Traceless2C),
      List.Forall₂ (fun e₁ e₂ => e₁.src = e₂.src ∧ e₁.dst = e₂.dst) edgesTrue edgesMeas ∧
      (List.zipWith (fun e₁ e₂ =>
        frobSq2C (fun i j => e₂.mat i j - e₁.mat i j)) edgesTrue edgesMeas).sum ≤ δ ^ 2 ∧
      IsCompatibleTuple edgesTrue T := by
  rintro ⟨edgesTrue, T, halign, herr, hcomp⟩
  have hnonzero : ∃ f : Fin n, T f ≠ ⟨0, 0, 0⟩ := by
    refine ⟨⟨0, hn⟩, ?_⟩
    intro h0
    have hq0 := hcomp.1 ⟨0, hn⟩
    rw [h0] at hq0
    unfold Traceless2C.q at hq0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero] at hq0
    exact zero_ne_one hq0
  have hstrict := hpos T hnonzero
  have hbound := i10_perturbation_residual_bound T edgesTrue edgesMeas δ halign hcomp.2 herr
  have hqsum : ∑ f : Fin n, w f * (T f).q.re = ∑ f : Fin n, w f := by
    refine Finset.sum_congr rfl (fun f _ => ?_)
    rw [hcomp.1 f, Complex.one_re, mul_one]
  rw [hqsum] at hstrict
  linarith

/-- **Claim I10 (Concrete Rational Margin Check on Equation 47)**: With `w = (1, 0, 0)` and
`δ = 1/6`, the odd-cycle obstruction satisfies strict positivity of `(49)`, certifying no
compatible population inside radius `1/6`. -/
theorem i10_odd_cycle_radius_certificate :
    let L₁₂ : Fin 2 → Fin 2 → ℂ := mat2C 1 Complex.I Complex.I (-1)
    let edges : List (PairEdge 3) := [⟨0, 1, id2C⟩, ⟨0, 2, id2C⟩, ⟨1, 2, L₁₂⟩]
    let w : Fin 3 → ℝ := fun f => if f = 0 then 1 else 0
    ∀ T : Fin 3 → Traceless2C, (∃ f : Fin 3, T f ≠ ⟨0, 0, 0⟩) →
      0 < residualFrobSq edges T - 4 * (1 / 6 : ℝ) ^ 2 * tupleFrobSq T -
        ∑ f : Fin 3, w f * (T f).q.re := by
  intro L₁₂ edges w T hnz
  have hwsum : ∑ f : Fin 3, w f * (T f).q.re = (T 0).q.re := by
    rw [Fin.sum_univ_three]
    have hw0 : w 0 = 1 := rfl
    have hw1 : w 1 = 0 := by
      change (if (1 : Fin 3) = 0 then (1 : ℝ) else 0) = 0
      simp
    have hw2 : w 2 = 0 := by
      change (if (2 : Fin 3) = 0 then (1 : ℝ) else 0) = 0
      simp
    rw [hw0, hw1, hw2]
    ring
  rw [hwsum]
  set p0r := (T 0).p.re
  set p0i := (T 0).p.im
  set b0r := (T 0).b.re
  set b0i := (T 0).b.im
  set c0r := (T 0).c.re
  set c0i := (T 0).c.im
  set p1r := (T 1).p.re
  set p1i := (T 1).p.im
  set b1r := (T 1).b.re
  set b1i := (T 1).b.im
  set c1r := (T 1).c.re
  set c1i := (T 1).c.im
  set p2r := (T 2).p.re
  set p2i := (T 2).p.im
  set b2r := (T 2).b.re
  set b2i := (T 2).b.im
  set c2r := (T 2).c.re
  set c2i := (T 2).c.im
  -- Decoupled symmetric+difference coordinates for Block 1 (real p, imag b/c) and Block 2
  set u0₁ := p0r
  set ubp₁ := (b0i + c0i) / 2
  set ubm₁ := (b0i - c0i) / 2
  set sp₁ := (p1r + p2r) / 2
  set dp₁ := (p1r - p2r) / 2
  set sbp₁ := (b1i + b2i + (c1i + c2i)) / 4
  set sbm₁ := (b1i + b2i - (c1i + c2i)) / 4
  set dbp₁ := (b1i - b2i + (c1i - c2i)) / 4
  set dbm₁ := (b1i - b2i - (c1i - c2i)) / 4
  set u0₂ := p0i
  set ubp₂ := (b0r + c0r) / 2
  set ubm₂ := (b0r - c0r) / 2
  set sp₂ := (p1i + p2i) / 2
  set dp₂ := (p1i - p2i) / 2
  set sbp₂ := (b1r + b2r + (c1r + c2r)) / 4
  set sbm₂ := (b1r + b2r - (c1r + c2r)) / 4
  set dbp₂ := (b1r - b2r + (c1r - c2r)) / 4
  set dbm₂ := (b1r - b2r - (c1r - c2r)) / 4
  let B1 : ℝ :=
    (25 / 9 : ℝ) * (u0₁ - 36 / 25 * sp₁) ^ 2 +
    (43 / 9 : ℝ) * (ubp₁ + 36 / 43 * sbp₁) ^ 2 +
    (25 / 9 : ℝ) * (ubm₁ - 36 / 25 * sbm₁) ^ 2 +
    (1304 / 225 : ℝ) * (sp₁ - 225 / 163 * dbp₁) ^ 2 +
    (104 / 9 : ℝ) * (dp₁ - 9 / 13 * sbp₁) ^ 2 +
    (13424 / 5031 : ℝ) * sbp₁ ^ 2 +
    (3104 / 225 : ℝ) * sbm₁ ^ 2 +
    (752 / 1467 : ℝ) * dbp₁ ^ 2 +
    (32 / 9 : ℝ) * dbm₁ ^ 2
  let B2 : ℝ :=
    (43 / 9 : ℝ) * (u0₂ + 36 / 43 * sp₂) ^ 2 +
    (25 / 9 : ℝ) * (ubp₂ - 36 / 25 * sbp₂) ^ 2 +
    (43 / 9 : ℝ) * (ubm₂ + 36 / 43 * sbm₂) ^ 2 +
    (3176 / 387 : ℝ) * (sp₂ + 387 / 397 * dbp₂) ^ 2 +
    (104 / 9 : ℝ) * (dp₂ + 9 / 13 * sbp₂) ^ 2 +
    (752 / 2925 : ℝ) * sbp₂ ^ 2 +
    (80 / 387 : ℝ) * sbm₂ ^ 2 +
    (13424 / 3573 : ℝ) * dbp₂ ^ 2 +
    (176 / 9 : ℝ) * dbm₂ ^ 2
  have hB1_nn : 0 ≤ B1 := by dsimp only [B1]; positivity
  have hB2_nn : 0 ≤ B2 := by dsimp only [B2]; positivity
  have he01 : frobSq2C (fun i j =>
      cMatMul (T 0).toMat id2C i j - cMatMul id2C (adjoint2C (T 1).toMat) i j) =
      (2 * (p0r - p1r) ^ 2 + (b0i + c1i) ^ 2 + (c0i + b1i) ^ 2) +
      (2 * (p0i + p1i) ^ 2 + (b0r - c1r) ^ 2 + (c0r - b1r) ^ 2) := by
    unfold frobSq2C cMatMul adjoint2C id2C Traceless2C.toMat mat2C
    simp only [Fin.sum_univ_two, Fin.isValue, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
      Complex.one_im, Complex.zero_re, Complex.zero_im, sq]
    dsimp only [p0r, p0i, b0r, b0i, c0r, c0i, p1r, p1i, b1r, b1i, c1r, c1i]
    ring
  have he02 : frobSq2C (fun i j =>
      cMatMul (T 0).toMat id2C i j - cMatMul id2C (adjoint2C (T 2).toMat) i j) =
      (2 * (p0r - p2r) ^ 2 + (b0i + c2i) ^ 2 + (c0i + b2i) ^ 2) +
      (2 * (p0i + p2i) ^ 2 + (b0r - c2r) ^ 2 + (c0r - b2r) ^ 2) := by
    unfold frobSq2C cMatMul adjoint2C id2C Traceless2C.toMat mat2C
    simp only [Fin.sum_univ_two, Fin.isValue, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
      Complex.one_im, Complex.zero_re, Complex.zero_im, sq]
    dsimp only [p0r, p0i, b0r, b0i, c0r, c0i, p2r, p2i, b2r, b2i, c2r, c2i]
    ring
  have he12 : frobSq2C (fun i j =>
      cMatMul (T 1).toMat L₁₂ i j - cMatMul L₁₂ (adjoint2C (T 2).toMat) i j) =
      ((p1r - b1i - p2r - b2i) ^ 2 + (p1r - b1i + c2i + p2r) ^ 2 +
        (c1i - p1r - p2r - b2i) ^ 2 + (p1r - c1i - c2i - p2r) ^ 2) +
      ((p1i + b1r + p2i - b2r) ^ 2 + (-p1i - b1r - c2r + p2i) ^ 2 +
        (c1r + p1i - p2i + b2r) ^ 2 + (c1r + p1i - c2r + p2i) ^ 2) := by
    have he00 : Complex.normSq (cMatMul (T 1).toMat L₁₂ 0 0 -
        cMatMul L₁₂ (adjoint2C (T 2).toMat) 0 0) =
        (p1r - b1i - p2r - b2i) ^ 2 + (p1i + b1r + p2i - b2r) ^ 2 := by
      dsimp only [L₁₂]
      unfold cMatMul adjoint2C Traceless2C.toMat mat2C
      simp only [Fin.sum_univ_two, Fin.isValue, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im, Complex.I_re,
        Complex.I_im, sq]
      dsimp only [p1r, p1i, b1r, b1i, p2r, p2i, b2r, b2i]
      ring
    have he01 : Complex.normSq (cMatMul (T 1).toMat L₁₂ 0 1 -
        cMatMul L₁₂ (adjoint2C (T 2).toMat) 0 1) =
        (p1r - b1i + c2i + p2r) ^ 2 + (-p1i - b1r - c2r + p2i) ^ 2 := by
      dsimp only [L₁₂]
      unfold cMatMul adjoint2C Traceless2C.toMat mat2C
      simp only [Fin.sum_univ_two, Fin.isValue, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
        Complex.one_im, Complex.I_re, Complex.I_im, sq]
      dsimp only [p1r, p1i, b1r, b1i, p2r, p2i, c2r, c2i]
      ring
    have he10 : Complex.normSq (cMatMul (T 1).toMat L₁₂ 1 0 -
        cMatMul L₁₂ (adjoint2C (T 2).toMat) 1 0) =
        (c1i - p1r - p2r - b2i) ^ 2 + (c1r + p1i - p2i + b2r) ^ 2 := by
      dsimp only [L₁₂]
      unfold cMatMul adjoint2C Traceless2C.toMat mat2C
      simp only [Fin.sum_univ_two, Fin.isValue, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
        Complex.one_im, Complex.I_re, Complex.I_im, sq]
      dsimp only [p1r, p1i, c1r, c1i, p2r, p2i, b2r, b2i]
      ring
    have he11 : Complex.normSq (cMatMul (T 1).toMat L₁₂ 1 1 -
        cMatMul L₁₂ (adjoint2C (T 2).toMat) 1 1) =
        (p1r - c1i - c2i - p2r) ^ 2 + (c1r + p1i - c2r + p2i) ^ 2 := by
      dsimp only [L₁₂]
      unfold cMatMul adjoint2C Traceless2C.toMat mat2C
      simp only [Fin.sum_univ_two, Fin.isValue, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
        Complex.one_im, Complex.I_re, Complex.I_im, sq]
      dsimp only [p1r, p1i, c1r, c1i, p2r, p2i, c2r, c2i]
      ring
    unfold frobSq2C
    rw [he00, he01, he10, he11]
    ring
  have htf : tupleFrobSq T =
      (2 * (p0r ^ 2 + p1r ^ 2 + p2r ^ 2) +
        (b0i ^ 2 + c0i ^ 2 + b1i ^ 2 + c1i ^ 2 + b2i ^ 2 + c2i ^ 2)) +
      (2 * (p0i ^ 2 + p1i ^ 2 + p2i ^ 2) +
        (b0r ^ 2 + c0r ^ 2 + b1r ^ 2 + c1r ^ 2 + b2r ^ 2 + c2r ^ 2)) := by
    unfold tupleFrobSq Traceless2C.frobSq
    rw [Fin.sum_univ_three]
    simp only [Complex.normSq_apply, sq]
    dsimp only [p0r, p0i, b0r, b0i, c0r, c0i, p1r, p1i, b1r, b1i, c1r, c1i,
      p2r, p2i, b2r, b2i, c2r, c2i]
    ring
  have hq0re : (T 0).q.re = (p0r ^ 2 - b0i * c0i) - (p0i ^ 2 - b0r * c0r) := by
    unfold Traceless2C.q
    simp only [Complex.add_re, Complex.mul_re, sq]
    dsimp only [p0r, p0i, b0r, b0i, c0r, c0i]
    ring
  have hB1_eq : (2 * (p0r - p1r) ^ 2 + (b0i + c1i) ^ 2 + (c0i + b1i) ^ 2) +
      (2 * (p0r - p2r) ^ 2 + (b0i + c2i) ^ 2 + (c0i + b2i) ^ 2) +
      ((p1r - b1i - p2r - b2i) ^ 2 + (p1r - b1i + c2i + p2r) ^ 2 +
        (c1i - p1r - p2r - b2i) ^ 2 + (p1r - c1i - c2i - p2r) ^ 2) -
      4 * (1 / 6 : ℝ) ^ 2 * (2 * (p0r ^ 2 + p1r ^ 2 + p2r ^ 2) +
        (b0i ^ 2 + c0i ^ 2 + b1i ^ 2 + c1i ^ 2 + b2i ^ 2 + c2i ^ 2)) -
      (p0r ^ 2 - b0i * c0i) = B1 := by
    dsimp only [B1, u0₁, ubp₁, ubm₁, sp₁, dp₁, sbp₁, sbm₁, dbp₁, dbm₁]
    ring
  have hB2_eq : (2 * (p0i + p1i) ^ 2 + (b0r - c1r) ^ 2 + (c0r - b1r) ^ 2) +
      (2 * (p0i + p2i) ^ 2 + (b0r - c2r) ^ 2 + (c0r - b2r) ^ 2) +
      ((p1i + b1r + p2i - b2r) ^ 2 + (-p1i - b1r - c2r + p2i) ^ 2 +
        (c1r + p1i - p2i + b2r) ^ 2 + (c1r + p1i - c2r + p2i) ^ 2) -
      4 * (1 / 6 : ℝ) ^ 2 * (2 * (p0i ^ 2 + p1i ^ 2 + p2i ^ 2) +
        (b0r ^ 2 + c0r ^ 2 + b1r ^ 2 + c1r ^ 2 + b2r ^ 2 + c2r ^ 2)) +
      (p0i ^ 2 - b0r * c0r) = B2 := by
    dsimp only [B2, u0₂, ubp₂, ubm₂, sp₂, dp₂, sbp₂, sbm₂, dbp₂, dbm₂]
    ring
  have hid : residualFrobSq edges T - 4 * (1 / 6 : ℝ) ^ 2 * tupleFrobSq T - (T 0).q.re =
      B1 + B2 := by
    unfold residualFrobSq
    simp only [edges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [he01, he02, he12, htf, hq0re]
    linarith [hB1_eq, hB2_eq]
  rw [hid]
  by_contra hle
  have hzero : B1 = 0 ∧ B2 = 0 := ⟨by linarith, by linarith⟩
  have hsq_zero : ∀ {c x : ℝ}, 0 < c → c * x ^ 2 = 0 → x = 0 := fun {c x} hc h =>
    sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hc.ne')
  have hsum2_zero : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → u + v = 0 → u = 0 ∧ v = 0 :=
    fun hu hv huv => ⟨le_antisymm (by linarith only [hv, huv]) hu,
      le_antisymm (by linarith only [hu, huv]) hv⟩
  have hsum9_zero : ∀ {x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ},
      0 ≤ x1 → 0 ≤ x2 → 0 ≤ x3 → 0 ≤ x4 → 0 ≤ x5 → 0 ≤ x6 → 0 ≤ x7 → 0 ≤ x8 → 0 ≤ x9 →
      x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 = 0 →
      x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 ∧ x6 = 0 ∧ x7 = 0 ∧ x8 = 0 ∧ x9 = 0 := by
    intro x1 x2 x3 x4 x5 x6 x7 x8 x9 h1 h2 h3 h4 h5 h6 h7 h8 h9 hsum
    have ha12 : 0 ≤ x1 + x2 := add_nonneg h1 h2
    have ha13 : 0 ≤ x1 + x2 + x3 := add_nonneg ha12 h3
    have ha14 : 0 ≤ x1 + x2 + x3 + x4 := add_nonneg ha13 h4
    have ha15 : 0 ≤ x1 + x2 + x3 + x4 + x5 := add_nonneg ha14 h5
    have ha16 : 0 ≤ x1 + x2 + x3 + x4 + x5 + x6 := add_nonneg ha15 h6
    have ha17 : 0 ≤ x1 + x2 + x3 + x4 + x5 + x6 + x7 := add_nonneg ha16 h7
    have ha18 : 0 ≤ x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 := add_nonneg ha17 h8
    rcases hsum2_zero ha18 h9 hsum with ⟨s18, r9⟩
    rcases hsum2_zero ha17 h8 s18 with ⟨s17, r8⟩
    rcases hsum2_zero ha16 h7 s17 with ⟨s16, r7⟩
    rcases hsum2_zero ha15 h6 s16 with ⟨s15, r6⟩
    rcases hsum2_zero ha14 h5 s15 with ⟨s14, r5⟩
    rcases hsum2_zero ha13 h4 s14 with ⟨s13, r4⟩
    rcases hsum2_zero ha12 h3 s13 with ⟨s12, r3⟩
    rcases hsum2_zero h1 h2 s12 with ⟨r1, r2⟩
    exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩
  have h1_all : u0₁ = 0 ∧ ubp₁ = 0 ∧ ubm₁ = 0 ∧ sp₁ = 0 ∧ dp₁ = 0 ∧
      sbp₁ = 0 ∧ sbm₁ = 0 ∧ dbp₁ = 0 ∧ dbm₁ = 0 := by
    have hB1z : B1 = 0 := hzero.1
    dsimp only [B1] at hB1z
    rcases hsum9_zero
      (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (by norm_num) (sq_nonneg _)) hB1z with
      ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩
    have e1 := hsq_zero (by norm_num) t1
    have e2 := hsq_zero (by norm_num) t2
    have e3 := hsq_zero (by norm_num) t3
    have e4 := hsq_zero (by norm_num) t4
    have e5 := hsq_zero (by norm_num) t5
    have e6 := hsq_zero (by norm_num) t6
    have e7 := hsq_zero (by norm_num) t7
    have e8 := hsq_zero (by norm_num) t8
    have e9 := hsq_zero (by norm_num) t9
    exact ⟨by linarith only [e1, e4, e6, e8], by linarith only [e2, e6],
      by linarith only [e3, e7], by linarith only [e4, e8], by linarith only [e5, e6],
      e6, e7, e8, e9⟩
  have h2_all : u0₂ = 0 ∧ ubp₂ = 0 ∧ ubm₂ = 0 ∧ sp₂ = 0 ∧ dp₂ = 0 ∧
      sbp₂ = 0 ∧ sbm₂ = 0 ∧ dbp₂ = 0 ∧ dbm₂ = 0 := by
    have hB2z : B2 = 0 := hzero.2
    dsimp only [B2] at hB2z
    rcases hsum9_zero
      (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (by norm_num) (sq_nonneg _)) hB2z with
      ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩
    have e1 := hsq_zero (by norm_num) t1
    have e2 := hsq_zero (by norm_num) t2
    have e3 := hsq_zero (by norm_num) t3
    have e4 := hsq_zero (by norm_num) t4
    have e5 := hsq_zero (by norm_num) t5
    have e6 := hsq_zero (by norm_num) t6
    have e7 := hsq_zero (by norm_num) t7
    have e8 := hsq_zero (by norm_num) t8
    have e9 := hsq_zero (by norm_num) t9
    exact ⟨by linarith only [e1, e4, e6, e8], by linarith only [e2, e6],
      by linarith only [e3, e7], by linarith only [e4, e8], by linarith only [e5, e6],
      e6, e7, e8, e9⟩
  obtain ⟨f, hf⟩ := hnz
  rcases h1_all with ⟨hp0r, hubp1, hubm1, hsp1, hdp1, hsbp1, hsbm1, hdbp1, hdbm1⟩
  rcases h2_all with ⟨hp0i, hubp2, hubm2, hsp2, hdp2, hsbp2, hsbm2, hdbp2, hdbm2⟩
  clear he01 he02 he12 htf hq0re hB1_eq hB2_eq hid hB1_nn hB2_nn hle hzero hsq_zero hsum2_zero
  have hp0r' : p0r = 0 := hp0r
  have hp0i' : p0i = 0 := hp0i
  have hb0r' : b0r = 0 := by linarith only [hubp2, hubm2]
  have hc0r' : c0r = 0 := by linarith only [hubp2, hubm2]
  have hb0i' : b0i = 0 := by linarith only [hubp1, hubm1]
  have hc0i' : c0i = 0 := by linarith only [hubp1, hubm1]
  have hp1r' : p1r = 0 := by linarith only [hsp1, hdp1]
  have hp2r' : p2r = 0 := by linarith only [hsp1, hdp1]
  have hp1i' : p1i = 0 := by linarith only [hsp2, hdp2]
  have hp2i' : p2i = 0 := by linarith only [hsp2, hdp2]
  have hb1i' : b1i = 0 := by linarith only [hsbp1, hsbm1, hdbp1, hdbm1]
  have hb2i' : b2i = 0 := by linarith only [hsbp1, hsbm1, hdbp1, hdbm1]
  have hc1i' : c1i = 0 := by linarith only [hsbp1, hsbm1, hdbp1, hdbm1]
  have hc2i' : c2i = 0 := by linarith only [hsbp1, hsbm1, hdbp1, hdbm1]
  have hb1r' : b1r = 0 := by linarith only [hsbp2, hsbm2, hdbp2, hdbm2]
  have hb2r' : b2r = 0 := by linarith only [hsbp2, hsbm2, hdbp2, hdbm2]
  have hc1r' : c1r = 0 := by linarith only [hsbp2, hsbm2, hdbp2, hdbm2]
  have hc2r' : c2r = 0 := by linarith only [hsbp2, hsbm2, hdbp2, hdbm2]
  rcases f with ⟨_ | _ | _ | k, hk⟩
  · apply hf; ext <;> [exact hp0r'; exact hp0i'; exact hb0r'; exact hb0i';
      exact hc0r'; exact hc0i']
  · apply hf; ext <;> [exact hp1r'; exact hp1i'; exact hb1r'; exact hb1i';
      exact hc1r'; exact hc1i']
  · apply hf; ext <;> [exact hp2r'; exact hp2i'; exact hb2r'; exact hb2i';
      exact hc2r'; exact hc2i']
  · omega

end ClaimI10

/-! ## Section 4: Claim H6 — One-Port Two-Real-Source IQ Manifold -/

section ClaimH6

/-- IQ imbalance forward map `c ↦ α c + β c̄`. -/
def iqImbalanceMap (α β c : ℂ) : ℂ :=
  α * c + β * starRingEnd ℂ c

/-- IQ imbalance inverse map `d ↦ (ᾱ d - β d̄) / (|α|² - |β|²)`. -/
noncomputable def iqImbalanceInv (α β d : ℂ) : ℂ :=
  (starRingEnd ℂ α * d - β * starRingEnd ℂ d) /
    ((Complex.normSq α - Complex.normSq β : ℝ) : ℂ)

/-- **Claim H6 (IQ Imbalance Invertibility & Real Independence Preservation)**: For `|α| ≠ |β|`,
`c ↦ α c + β c̄` is real-linearly invertible and scales the real determinant `Im(c₁ c̄₂)` by
`|α|² - |β|²`. -/
theorem h6_iq_imbalance_inverse (α β c₁ c₂ : ℂ)
    (himb : Complex.normSq α ≠ Complex.normSq β) :
    iqImbalanceInv α β (iqImbalanceMap α β c₁) = c₁ ∧
    iqImbalanceMap α β (iqImbalanceInv α β c₁) = c₁ ∧
    (iqImbalanceMap α β c₁ * starRingEnd ℂ (iqImbalanceMap α β c₂)).im =
      (Complex.normSq α - Complex.normSq β) * (c₁ * starRingEnd ℂ c₂).im := by
  have hden_ne : ((Complex.normSq α - Complex.normSq β : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr himb)
  have hnorm_eq : ∀ z : ℂ, (Complex.normSq z : ℂ) = z * starRingEnd ℂ z := fun z =>
    (Complex.mul_conj z).symm
  have hden_ne' : α * starRingEnd ℂ α - β * starRingEnd ℂ β ≠ 0 := by
    rw [← hnorm_eq α, ← hnorm_eq β, ← Complex.ofReal_sub]
    exact hden_ne
  have hss : ∀ z : ℂ, starRingEnd ℂ (starRingEnd ℂ z) = z := fun z =>
    Complex.ext (by simp) (by simp)
  refine ⟨?_, ?_, ?_⟩
  · unfold iqImbalanceInv iqImbalanceMap
    simp only [map_add, map_mul, hss, Complex.ofReal_sub, hnorm_eq]
    rw [div_eq_iff hden_ne']
    ring
  · unfold iqImbalanceInv iqImbalanceMap
    simp only [map_div₀, map_sub, map_mul, hss, Complex.conj_ofReal]
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hden_ne]
    rw [Complex.ofReal_sub, hnorm_eq α, hnorm_eq β]
    ring
  · unfold iqImbalanceMap
    simp only [Complex.normSq_apply, map_add, map_mul, hss, Complex.mul_im, Complex.add_im,
      Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

/-- One-port physical constraint: all vertices share a common purely imaginary first diagonal
`p_f = i * t` for a common `t : ℝ`. -/
def IsOnePortTuple {n : ℕ} (t : ℝ) (T : Fin n → Traceless2C) : Prop :=
  ∀ f : Fin n, (T f).p = Complex.I * (t : ℂ)

/-- **Claim H6 (Exact One-Port Representation Theorem, Equation 50)**:
1. Necessity: If `T_f` (`q(T_f) = 1`) has eigenvectors `(1, z_{f1})ᵀ` (eigenvalue `+1`) and
   `(1, z_{f2})ᵀ` (eigenvalue `-1`) whose slope ratio `z_{f1} / z_{f2}` is constant across `f`,
  has unit modulus, and differs from `1`, then `p_f = (z_{f2}+z_{f1})/(z_{f2}-z_{f1}) = i * t`
   for a single common real `t : ℝ` at every vertex, and `b_f * c_f = 1 + t^2 > 0`.
2. Sufficiency: Conversely, any trace-free involutions satisfying `q(T_f) = 1` and `p_f = i * t`
   for a common real `t` satisfy `b_f ≠ 0, c_f ≠ 0` and are realized by common real-independent
   coefficients `d₁ = 1, d₂ = t + i` and nonzero scalar filter gains `(H₊(f), H₋(f))`. -/
theorem h6_one_port_characterization {n : ℕ} (_hn : 0 < n) :
    (∀ (T : Fin n → Traceless2C) (z₁ z₂ : Fin n → ℂ) (r : ℂ),
      (∀ f, (T f).q = 1) →
      (∀ f, mulVec2C (T f).toMat (fun i => if i = 0 then 1 else z₁ f) =
        (fun i => if i = 0 then 1 else z₁ f)) →
      (∀ f, mulVec2C (T f).toMat (fun i => if i = 0 then 1 else z₂ f) =
        (fun i => -(if i = 0 then 1 else z₂ f))) →
      (∀ f, z₂ f ≠ 0 ∧ z₁ f = r * z₂ f) →
      Complex.normSq r = 1 → r ≠ 1 →
      ∃ t : ℝ, IsOnePortTuple t T ∧ ∀ f, Complex.normSq (T f).b > 0 ∧
        (T f).b * (T f).c = 1 + (t : ℂ) ^ 2) ∧
    (∀ (t : ℝ) (T : Fin n → Traceless2C),
      (∀ f, (T f).q = 1) → IsOnePortTuple t T →
      ∃ d₁ d₂ : ℂ, (d₁ * starRingEnd ℂ d₂).im ≠ 0 ∧
        ∀ f, ∃ Hplus Hminus : ℂ, Hplus ≠ 0 ∧ Hminus ≠ 0 ∧
          (T f).b ≠ 0 ∧ (T f).c ≠ 0 ∧
          mulVec2C (T f).toMat (fun i => if i = 0 then Hplus * d₁ else
            starRingEnd ℂ Hminus * starRingEnd ℂ d₁) =
            (fun i => if i = 0 then Hplus * d₁ else starRingEnd ℂ Hminus * starRingEnd ℂ d₁) ∧
          mulVec2C (T f).toMat (fun i => if i = 0 then Hplus * d₂ else
            starRingEnd ℂ Hminus * starRingEnd ℂ d₂) =
            (fun i => -(if i = 0 then Hplus * d₂ else
              starRingEnd ℂ Hminus * starRingEnd ℂ d₂))) := by
  constructor
  · intro T z₁ z₂ r hq heig1 heig2 hratio hnorm1 hrne1
    have hp_val : ∀ f, (T f).p = (1 + r) / (1 - r) := by
      intro f
      have h1 := congrFun (heig1 f) 0
      have h2 := congrFun (heig2 f) 0
      unfold mulVec2C Traceless2C.toMat mat2C at h1 h2
      change (T f).p * 1 + (T f).b * z₁ f = 1 at h1
      change (T f).p * 1 + (T f).b * z₂ f = -1 at h2
      have h1' : (T f).p + (T f).b * z₁ f = 1 := by linear_combination h1
      have h2' : (T f).p + (T f).b * z₂ f = -1 := by linear_combination h2
      have hadd : 2 * (T f).p + (T f).b * (z₁ f + z₂ f) = 0 := by linear_combination h1' + h2'
      have hsub : (T f).b * (z₁ f - z₂ f) = 2 := by linear_combination h1' - h2'
      have hbz : (T f).b ≠ 0 := by
        intro hb0
        rw [hb0, zero_mul] at hsub
        exact (by norm_num : (2 : ℂ) ≠ 0) hsub.symm
      have hzdiff : z₁ f - z₂ f ≠ 0 := by
        intro hd0
        rw [hd0, mul_zero] at hsub
        exact (by norm_num : (2 : ℂ) ≠ 0) hsub.symm
      have h1mr : 1 - r ≠ 0 := sub_ne_zero.mpr hrne1.symm
      have hz2ne : z₂ f ≠ 0 := (hratio f).1
      have hz1eq : z₁ f = r * z₂ f := (hratio f).2
      have hp_eq : (T f).p * (z₁ f - z₂ f) = -(z₁ f + z₂ f) := by
        apply mul_left_cancel₀ hbz
        linear_combination (T f).p * hsub + hadd
      rw [hz1eq] at hp_eq
      have hp_eq2 : (T f).p * ((r - 1) * z₂ f) = -((r + 1) * z₂ f) := by
        linear_combination hp_eq
      have hcancel : (T f).p * (r - 1) = -(r + 1) := by
        apply mul_right_cancel₀ hz2ne
        linear_combination hp_eq2
      field_simp [h1mr]
      linear_combination -hcancel
    have hre_zero : ((1 + r) / (1 - r)).re = 0 := by
      have h1mr : 1 - r ≠ 0 := sub_ne_zero.mpr hrne1.symm
      have hns : r.re ^ 2 + r.im ^ 2 = 1 := by
        rw [Complex.normSq_apply] at hnorm1
        linarith
      rw [Complex.div_re, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im]
      have hden_pos : 0 < Complex.normSq (1 - r) := Complex.normSq_pos.mpr h1mr
      have hnum : (1 + r.re) * (1 - r.re) + r.im * (-r.im) = 0 := by linarith
      field_simp [hden_pos.ne']
      linarith [hnum]
    let t : ℝ := ((1 + r) / (1 - r)).im
    refine ⟨t, ?_, ?_⟩
    · intro f
      rw [hp_val f]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im,
          Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
        exact hre_zero
      · simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_re, Complex.I_im,
          Complex.ofReal_im, zero_mul, one_mul, zero_add, t]
    · intro f
      have hp_eq : (T f).p = Complex.I * (t : ℂ) := by
        rw [hp_val f]
        apply Complex.ext
        · simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im,
            Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
          exact hre_zero
        · simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_re, Complex.I_im,
            Complex.ofReal_im, zero_mul, one_mul, zero_add, t]
      have hqf := hq f
      unfold Traceless2C.q at hqf
      rw [hp_eq] at hqf
      have hbc : (T f).b * (T f).c = 1 + (t : ℂ) ^ 2 := by
        have hI2 : (Complex.I * (t : ℂ)) ^ 2 = -((t : ℂ) ^ 2) := by
          calc
            (Complex.I * (t : ℂ)) ^ 2 = Complex.I ^ 2 * (t : ℂ) ^ 2 := by ring
            _ = -1 * (t : ℂ) ^ 2 := by rw [Complex.I_sq]
            _ = -((t : ℂ) ^ 2) := by ring
        linear_combination hqf - hI2
      have hbc_ne : (T f).b * (T f).c ≠ 0 := by
        rw [hbc]
        intro hc0
        have hre := congrArg Complex.re hc0
        simp only [Complex.add_re, Complex.one_re, sq, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
        nlinarith [sq_nonneg t]
      have hb_ne : (T f).b ≠ 0 := (mul_ne_zero_iff.mp hbc_ne).1
      exact ⟨Complex.normSq_pos.mpr hb_ne, hbc⟩
  · intro t T hq hport
    let d₁ : ℂ := 1
    let d₂ : ℂ := (t : ℂ) + Complex.I
    refine ⟨d₁, d₂, ?_, ?_⟩
    · dsimp only [d₁, d₂]
      simp only [one_mul, map_add, Complex.conj_ofReal, Complex.conj_I, Complex.add_im,
        Complex.ofReal_im]
      norm_num
    · intro f
      have hpf : (T f).p = Complex.I * (t : ℂ) := hport f
      have hqf : (T f).p ^ 2 + (T f).b * (T f).c = 1 := hq f
      rw [hpf] at hqf
      have hbc : (T f).b * (T f).c = 1 + (t : ℂ) ^ 2 := by
        have hI2 : (Complex.I * (t : ℂ)) ^ 2 = -((t : ℂ) ^ 2) := by
          calc
            (Complex.I * (t : ℂ)) ^ 2 = Complex.I ^ 2 * (t : ℂ) ^ 2 := by ring
            _ = -1 * (t : ℂ) ^ 2 := by rw [Complex.I_sq]
            _ = -((t : ℂ) ^ 2) := by ring
        linear_combination hqf - hI2
      have h1t_ne : (1 + (t : ℂ) ^ 2) ≠ 0 := by
        intro hc0
        have hre := congrArg Complex.re hc0
        simp only [Complex.add_re, Complex.one_re, sq, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
        nlinarith [sq_nonneg t]
      have hbc_ne : (T f).b * (T f).c ≠ 0 := hbc.symm ▸ h1t_ne
      have hb_ne : (T f).b ≠ 0 := (mul_ne_zero_iff.mp hbc_ne).1
      have hc_ne : (T f).c ≠ 0 := (mul_ne_zero_iff.mp hbc_ne).2
      let zf1 : ℂ := (1 - Complex.I * (t : ℂ)) / (T f).b
      have hzf1_ne : zf1 ≠ 0 := by
        apply div_ne_zero _ hb_ne
        intro hc0
        have hre := congrArg Complex.re hc0
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.zero_re] at hre
        linarith
      have hss : starRingEnd ℂ (starRingEnd ℂ zf1) = zf1 :=
        Complex.ext (by simp) (by simp)
      have h_ite0 : ∀ a b : ℂ, (if (0 : Fin 2) = 0 then a else b) = a :=
        fun _ _ => by simp
      have h_ite1 : ∀ a b : ℂ, (if (1 : Fin 2) = 0 then a else b) = b :=
        fun _ _ => by simp
      refine ⟨1, starRingEnd ℂ zf1, one_ne_zero, ?_, hb_ne, hc_ne, ?_, ?_⟩
      · intro hc0
        exact hzf1_ne ((starRingEnd ℂ).injective (by rw [hc0, map_zero]))
      · rw [vec2C_eq_iff]
        unfold mulVec2C Traceless2C.toMat mat2C
        rw [h_ite0, h_ite1, hpf, hss]
        simp only [Fin.isValue]
        refine ⟨?_, ?_⟩
        · dsimp only [zf1, d₁]; simp only [mul_one, one_mul]; field_simp [hb_ne]; ring
        · have hc_eq : (T f).c = (1 + (t : ℂ) ^ 2) / (T f).b := by
            field_simp [hb_ne]; linear_combination hbc.symm
          rw [hc_eq]
          dsimp only [zf1, d₁]
          simp only [mul_one, one_mul]
          field_simp [hb_ne]
          have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          linear_combination (t : ℂ) ^ 2 * hI2
      · rw [vec2C_eq_iff]
        unfold mulVec2C Traceless2C.toMat mat2C
        rw [h_ite0, h_ite1, hpf, hss]
        simp only [Fin.isValue]
        dsimp only [d₂]
        rw [one_mul]
        have hratio_d : zf1 * starRingEnd ℂ ((t : ℂ) + Complex.I) =
            ((-1 - Complex.I * (t : ℂ)) / (T f).b) * ((t : ℂ) + Complex.I) := by
          simp only [zf1, map_add, Complex.conj_ofReal, Complex.conj_I]
          field_simp [hb_ne]
          have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          linear_combination 2 * (t : ℂ) * hI2
        refine ⟨?_, ?_⟩
        · rw [hratio_d]
          field_simp [hb_ne]
          ring
        · have hc_eq : (T f).c = (1 + (t : ℂ) ^ 2) / (T f).b := by
            field_simp [hb_ne]; linear_combination hbc.symm
          rw [hc_eq, hratio_d]
          field_simp [hb_ne]
          have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          linear_combination ((t : ℂ) + Complex.I) * (t : ℂ) ^ 2 * hI2

/-- **Claim H6 (Global Exchange Negates `t`)**: Negating a one-port tuple negates its
common parameter `t`. -/
theorem h6_global_exchange_negates_t {n : ℕ} (t : ℝ) (T : Fin n → Traceless2C)
    (hport : IsOnePortTuple t T) :
    IsOnePortTuple (-t) (negTuple T) := by
  intro f
  unfold negTuple Traceless2C.neg
  rw [hport f]
  push_cast
  ring

end ClaimH6

/-! ## Section 5: Claim I11 — Sharp Identifiability of the Constrained One-Port Model -/

section ClaimI11

/-- Diagonalized odd-cycle one-port normal-form equation `(52)`:
`∑ j, h j * (u j)^2 + 2 * t * a * u_lin = 1 - c' * t^2`. -/
def OddCycleEq {r : ℕ} (h : Fin r → ℝ) (a c' t : ℝ) (u : Fin r → ℝ) (u_lin : ℝ) : Prop :=
  (∑ j : Fin r, h j * (u j) ^ 2) + 2 * t * a * u_lin = 1 - c' * t ^ 2

/-- **Claim I11 (Equation 52, Odd-Cycle Signed Interval and Fiber Rules)**:
1. If `t * a ≠ 0`, every `s = t^2 > 0` is feasible (`u = 0, u_lin = (1 - c' t^2) / (2 t a)`),
   and if `r ≥ 1` then there are infinitely many (at least 2 distinct) solutions.
2. If `a = 0` and all `h j < 0`, then feasibility requires `1 - c' t^2 ≤ 0` (so `c' > 0` and
   `t^2 ≥ 1 / c'`).
3. If `a = 0` and all `h j > 0`, then feasibility requires `1 - c' t^2 ≥ 0` (so if `c' > 0`,
   `t^2 ≤ 1 / c'`).
4. If `r = 1`, `a = 0`, and `h 0 * (1 - c' t^2) > 0`, there are exactly two opposite solutions. -/
theorem i11_odd_cycle_interval_and_fiber :
    (∀ {r : ℕ} (h : Fin r → ℝ) (a c' t : ℝ), t * a ≠ 0 →
      (∃ u u_lin, OddCycleEq h a c' t u u_lin) ∧
      (0 < r → (∀ j, h j ≠ 0) → ∃ u₁ ul₁ u₂ ul₂,
        OddCycleEq h a c' t u₁ ul₁ ∧ OddCycleEq h a c' t u₂ ul₂ ∧ (u₁ ≠ u₂ ∨ ul₁ ≠ ul₂))) ∧
    (∀ {r : ℕ} (h : Fin r → ℝ) (c' t : ℝ) (u : Fin r → ℝ) (ul : ℝ),
      (∀ j, h j ≤ 0) → OddCycleEq h 0 c' t u ul → 1 - c' * t ^ 2 ≤ 0) ∧
    (∀ {r : ℕ} (h : Fin r → ℝ) (c' t : ℝ) (u : Fin r → ℝ) (ul : ℝ),
      (∀ j, 0 ≤ h j) → OddCycleEq h 0 c' t u ul → 0 ≤ 1 - c' * t ^ 2) ∧
    (∀ (h0 c' t : ℝ), 0 < h0 * (1 - c' * t ^ 2) →
      let u_pos : Fin 1 → ℝ := fun _ => Real.sqrt ((1 - c' * t ^ 2) / h0)
      let u_neg : Fin 1 → ℝ := fun _ => -Real.sqrt ((1 - c' * t ^ 2) / h0)
      OddCycleEq (fun _ => h0) 0 c' t u_pos 0 ∧
      OddCycleEq (fun _ => h0) 0 c' t u_neg 0 ∧
      u_pos ≠ u_neg ∧
      ∀ (u : Fin 1 → ℝ) (ul : ℝ), OddCycleEq (fun _ => h0) 0 c' t u ul →
        u = u_pos ∨ u = u_neg) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r h a c' t hta
    have ht_ne : t ≠ 0 := left_ne_zero_of_mul hta
    have ha_ne : a ≠ 0 := right_ne_zero_of_mul hta
    refine ⟨⟨fun _ => 0, (1 - c' * t ^ 2) / (2 * t * a), ?_⟩, ?_⟩
    · unfold OddCycleEq
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        Finset.sum_const_zero, zero_add]
      field_simp [ht_ne, ha_ne]
    · intro hr _
      let j0 : Fin r := ⟨0, hr⟩
      refine ⟨fun _ => 0, (1 - c' * t ^ 2) / (2 * t * a),
        fun j => if j = j0 then 1 else 0, (1 - c' * t ^ 2 - h j0) / (2 * t * a), ?_, ?_, ?_⟩
      · unfold OddCycleEq
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          Finset.sum_const_zero, zero_add]
        field_simp [ht_ne, ha_ne]
      · unfold OddCycleEq
        have hsum : ∑ j : Fin r, h j * (if j = j0 then (1 : ℝ) else 0) ^ 2 = h j0 := by
          have hitem : ∀ j : Fin r, h j * (if j = j0 then (1 : ℝ) else 0) ^ 2 =
              if j = j0 then h j0 else 0 := by
            intro j
            by_cases hj : j = j0
            · subst hj
              have ha : (if j0 = j0 then (1 : ℝ) else 0) = 1 := by simp
              have hb : (if j0 = j0 then h j0 else 0) = h j0 := by simp
              rw [ha, hb, one_pow, mul_one]
            · have ha : (if j = j0 then (1 : ℝ) else 0) = 0 := by simp [hj]
              have hb : (if j = j0 then h j0 else 0) = 0 := by simp [hj]
              rw [ha, hb]
              ring
          rw [Finset.sum_congr rfl (fun j _ => hitem j), Finset.sum_ite_eq']
          have hmem : (if j0 ∈ (Finset.univ : Finset (Fin r)) then h j0 else 0) = h j0 := by
            simp
          exact hmem
        rw [hsum]
        field_simp [ht_ne, ha_ne]
        ring
      · left
        intro hEq
        have h0 := congrFun hEq j0
        have hite : (if j0 = j0 then (1 : ℝ) else 0) = 1 := by simp
        rw [hite] at h0
        exact zero_ne_one h0
  · intro r h c' t u ul hneg heq
    unfold OddCycleEq at heq
    have hsum : ∑ j : Fin r, h j * u j ^ 2 ≤ 0 :=
      Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonpos_of_nonneg (hneg j) (sq_nonneg _))
    linarith
  · intro r h c' t u ul hpos heq
    unfold OddCycleEq at heq
    have hsum : 0 ≤ ∑ j : Fin r, h j * u j ^ 2 :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (hpos j) (sq_nonneg _))
    linarith
  · intro h0 c' t hprod u_pos u_neg
    have hdiv_pos : 0 < (1 - c' * t ^ 2) / h0 := by
      rcases mul_pos_iff.mp hprod with ⟨hp1, hp2⟩ | ⟨hn1, hn2⟩
      · exact div_pos hp2 hp1
      · exact div_pos_of_neg_of_neg hn2 hn1
    have hh0 : h0 ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hprod
      exact lt_irrefl 0 hprod
    have hsq_val : h0 * (Real.sqrt ((1 - c' * t ^ 2) / h0)) ^ 2 = 1 - c' * t ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt hdiv_pos)]
      field_simp [hh0]
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold OddCycleEq
      rw [Fin.sum_univ_one]
      simp only [u_pos, mul_zero, add_zero]
      exact hsq_val
    · unfold OddCycleEq
      rw [Fin.sum_univ_one]
      simp only [u_neg, neg_sq, mul_zero, add_zero]
      exact hsq_val
    · intro hEq
      have h0_eq := congrFun hEq 0
      simp only [u_pos, u_neg] at h0_eq
      have hrt_pos : 0 < Real.sqrt ((1 - c' * t ^ 2) / h0) := Real.sqrt_pos.mpr hdiv_pos
      linarith
    · intro u _ heq
      unfold OddCycleEq at heq
      rw [Fin.sum_univ_one] at heq
      simp only [mul_zero, zero_mul, add_zero] at heq
      have husq : (u 0) ^ 2 = (1 - c' * t ^ 2) / h0 := by
        field_simp [hh0]
        linarith
      have hdiff : (u 0 - Real.sqrt ((1 - c' * t ^ 2) / h0)) *
          (u 0 + Real.sqrt ((1 - c' * t ^ 2) / h0)) = 0 := by
        have hsq2 : (Real.sqrt ((1 - c' * t ^ 2) / h0)) ^ 2 = (1 - c' * t ^ 2) / h0 :=
          Real.sq_sqrt (le_of_lt hdiv_pos)
        linear_combination husq - hsq2
      rcases mul_eq_zero.mp hdiff with h | h
      · left
        funext i
        have hi : i = 0 := Fin.ext (by omega)
        subst hi
        dsimp only [u_pos]
        linear_combination h
      · right
        funext i
        have hi : i = 0 := Fin.ext (by omega)
        subst hi
        dsimp only [u_neg]
        linear_combination h

/-- **Claim I11 (Equations 53-54, Bipartite Quadratic Fiber)**:
In the bipartite one-port reduction:
- Dimension 0 (`U = 0`): `(β γ - 1) t² = 1`, feasible iff `β γ - 1` is real positive.
- Dimension 1 (`v w z² + (β w + γ v) t z + (β γ - 1) t² - 1 = 0`): quadratic root count
  governed by the affine-in-`s` discriminant `lin² - 4 a c`. -/
theorem i11_bipartite_quadratic_fiber :
    (∀ (β γ : ℂ) (t : ℝ),
      ((β * (t : ℂ)) * (γ * (t : ℂ)) = 1 + (t : ℂ) ^ 2 ↔
        (β * γ - 1) * (t : ℂ) ^ 2 = 1)) ∧
    (∀ (β γ v w : ℂ) (t : ℝ),
      let a := v * w
      let lin := (β * w + γ * v) * (t : ℂ)
      let c := (β * γ - 1) * (t : ℂ) ^ 2 - 1
      (∀ z : ℂ, (β * (t : ℂ) + v * z) * (γ * (t : ℂ) + w * z) = 1 + (t : ℂ) ^ 2 ↔
        a * z ^ 2 + lin * z + c = 0) ∧
      (a ≠ 0 → ∃ z₁ z₂ : ℂ,
        a * z₁ ^ 2 + lin * z₁ + c = 0 ∧ a * z₂ ^ 2 + lin * z₂ + c = 0 ∧
        (lin ^ 2 - 4 * a * c = 0 → ∀ z, a * z ^ 2 + lin * z + c = 0 → z = z₁) ∧
        (lin ^ 2 - 4 * a * c ≠ 0 → z₁ ≠ z₂))) := by
  constructor
  · intro β γ t
    constructor <;> intro h <;> linear_combination h
  · intro β γ v w t a lin c
    constructor
    · intro z
      constructor <;> intro h <;> linear_combination h
    · intro ha
      by_cases hdisc : lin ^ 2 - 4 * a * c = 0
      · let z₀ : ℂ := -lin / (2 * a)
        have hrew : a * z₀ ^ 2 + lin * z₀ + c = -(lin ^ 2 - 4 * a * c) / (4 * a) := by
          dsimp only [z₀]; field_simp [ha]; ring
        refine ⟨z₀, z₀, ?_, ?_, ?_, ?_⟩
        · rw [hrew, hdisc, neg_zero, zero_div]
        · rw [hrew, hdisc, neg_zero, zero_div]
        · intro _ z hz
          have hsq : (2 * a * z + lin) ^ 2 = 0 := by linear_combination 4 * a * hz + hdisc
          have hlin : 2 * a * z + lin = 0 := eq_zero_of_pow_eq_zero hsq
          dsimp only [z₀]
          rw [eq_div_iff (mul_ne_zero (by norm_num) ha)]
          linear_combination hlin
        · intro hne; exact False.elim (hne hdisc)
      · obtain ⟨δ, hδ⟩ := exists_csqrt_of_ne_zero hdisc
        let z₁ : ℂ := (-lin + δ) / (2 * a)
        let z₂ : ℂ := (-lin - δ) / (2 * a)
        have hrew1 : a * z₁ ^ 2 + lin * z₁ + c = (δ ^ 2 - (lin ^ 2 - 4 * a * c)) / (4 * a) := by
          dsimp only [z₁]; field_simp [ha]; ring
        have hrew2 : a * z₂ ^ 2 + lin * z₂ + c = (δ ^ 2 - (lin ^ 2 - 4 * a * c)) / (4 * a) := by
          dsimp only [z₂]; field_simp [ha]; ring
        refine ⟨z₁, z₂, ?_, ?_, ?_, ?_⟩
        · rw [hrew1, hδ, sub_self, zero_div]
        · rw [hrew2, hδ, sub_self, zero_div]
        · intro hz0; exact False.elim (hdisc hz0)
        · intro _ hEq
          have hdiff : z₁ - z₂ = δ / a := by
            simp only [z₁, z₂]; field_simp [ha]; ring
          rw [hEq, sub_self] at hdiff
          have hδ0 : δ = 0 := by
            have hmul : δ = 0 * a := (div_eq_iff ha).mp hdiff.symm
            simpa only [zero_mul] using hmul
          rw [hδ0] at hδ
          exact hdisc (by linear_combination -hδ)

/-- **Claim I11 (Equation 60, Rank-One Anchor Equation)**: For `t : ℝ`, `λ ∈ {1, -1}`, and
`a = (a₁, a₂)` with `a₁ ≠ 0, a₂ ≠ 0`, `b_f = (λ - i t) a₁ / a₂` and `c_f = (λ + i t) a₂ / a₁`
is the unique `Traceless2C` satisfying `p = i t`, `q = 1`, and `T a = λ a`. -/
theorem i11_rank1_anchor_equation (t : ℝ) (lam : ℂ) (hlam : lam = 1 ∨ lam = -1)
    (a : Fin 2 → ℂ) (ha₀ : a 0 ≠ 0) (ha₁ : a 1 ≠ 0) :
    let b0 : ℂ := (lam - Complex.I * (t : ℂ)) * a 0 / a 1
    let c0 : ℂ := (lam + Complex.I * (t : ℂ)) * a 1 / a 0
    let T0 : Traceless2C := ⟨Complex.I * (t : ℂ), b0, c0⟩
    (Complex.I * (t : ℂ) - lam) * a 0 + b0 * a 1 = 0 ∧
    T0.q = 1 ∧
    mulVec2C T0.toMat a = (fun i => lam * a i) ∧
    (∀ T : Traceless2C, T.p = Complex.I * (t : ℂ) → T.q = 1 →
      mulVec2C T.toMat a = (fun i => lam * a i) → T = T0) := by
  intro b0 c0 T0
  have hlam2 : lam ^ 2 = 1 := by
    rcases hlam with rfl | rfl <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [b0]; field_simp [ha₁]; ring
  · unfold T0 Traceless2C.q
    simp only [b0, c0]
    have hq_alg : ((lam - Complex.I * (t : ℂ)) * a 0 / a 1) *
        ((lam + Complex.I * (t : ℂ)) * a 1 / a 0) = lam ^ 2 - (Complex.I * (t : ℂ)) ^ 2 := by
      field_simp [ha₀, ha₁]
      ring
    rw [hq_alg]
    linear_combination hlam2
  · rw [vec2C_eq_iff]
    unfold mulVec2C T0 Traceless2C.toMat mat2C
    simp only [b0, c0]
    refine ⟨?_, ?_⟩
    · field_simp [ha₁]; ring
    · field_simp [ha₀]; ring
  · intro T hp _ heig
    have h0 := congrFun heig 0
    have h1 := congrFun heig 1
    unfold mulVec2C Traceless2C.toMat mat2C at h0 h1
    rw [hp] at h0 h1
    have hb_eq : T.b = b0 := by
      simp only [b0]; field_simp [ha₁]; linear_combination h0
    have hc_eq : T.c = c0 := by
      simp only [c0]; field_simp [ha₀]; linear_combination h1
    ext
    · rw [hp]
    · rw [hb_eq]
    · rw [hc_eq]

/-- **Claim I11 (Global Fiber Counting Rule)**: Given `k` component fiber maps symmetric
under `t ↦ -t` (`neg`), global identifiability holds iff the intersection `I` of feasible
`s = t²` sets is a singleton `{s₀}` with unique fibers at `√s₀` when `s₀ > 0`, and at `s₀ = 0`
a unique component with exactly two opposite solutions (and all others singletons or `k = 1`). -/
theorem i11_global_fiber_count {k : ℕ} (Sol : Fin k → ℝ → Set (Fin 1 → Traceless2C))
    (hsym : ∀ j t x, x ∈ Sol j t ↔ negTuple x ∈ Sol j (-t))
    (hnonneg_neg : ∀ j x, x ∈ Sol j 0 → negTuple x ≠ x) :
    let Feasible : Set ℝ := { s : ℝ | 0 ≤ s ∧ ∀ j : Fin k, ∃ x, x ∈ Sol j (Real.sqrt s) }
    (Feasible = ∅ → ¬ ∃ (t : ℝ) (X : Fin k → Fin 1 → Traceless2C),
      ∀ j, X j ∈ Sol j t) ∧
    (∀ s₁ s₂ : ℝ, s₁ ∈ Feasible → s₂ ∈ Feasible → s₁ ≠ s₂ →
      ∃ (t₁ t₂ : ℝ) (X₁ X₂ : Fin k → Fin 1 → Traceless2C),
        (∀ j, X₁ j ∈ Sol j t₁) ∧ (∀ j, X₂ j ∈ Sol j t₂) ∧
        t₁ ^ 2 ≠ t₂ ^ 2) ∧
    (∀ s₀ : ℝ, 0 < s₀ → Feasible = {s₀} →
      ((∀ (t₁ t₂ : ℝ) (X₁ X₂ : Fin k → Fin 1 → Traceless2C),
          (∀ j, X₁ j ∈ Sol j t₁) → (∀ j, X₂ j ∈ Sol j t₂) →
          (t₁ = t₂ ∧ X₁ = X₂) ∨ (t₁ = -t₂ ∧ ∀ j, X₁ j = negTuple (X₂ j))) ↔
       (∀ j : Fin k, ∃! x, x ∈ Sol j (Real.sqrt s₀)))) ∧
    (0 < k → Feasible = {0} →
      ((∀ (t₁ t₂ : ℝ) (X₁ X₂ : Fin k → Fin 1 → Traceless2C),
          (∀ j, X₁ j ∈ Sol j t₁) → (∀ j, X₂ j ∈ Sol j t₂) →
          (t₁ = t₂ ∧ X₁ = X₂) ∨ (t₁ = -t₂ ∧ ∀ j, X₁ j = negTuple (X₂ j))) ↔
       (k = 1 ∧ ∀ j : Fin k, ∃ x, x ∈ Sol j 0 ∧ ∀ y, y ∈ Sol j 0 → y = x ∨ y = negTuple x))) := by
  intro Feasible
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hempty ⟨t, X, hX⟩
    have hs_mem : t ^ 2 ∈ Feasible := by
      refine ⟨sq_nonneg t, fun j => ?_⟩
      rw [Real.sqrt_sq_eq_abs]
      by_cases ht : 0 ≤ t
      · rw [abs_of_nonneg ht]; exact ⟨X j, hX j⟩
      · have hlt : t < 0 := lt_of_not_ge ht
        rw [abs_of_neg hlt]
        exact ⟨negTuple (X j), (hsym j t (X j)).mp (hX j)⟩
    rw [hempty] at hs_mem
    exact hs_mem
  · intro s₁ s₂ hs₁ hs₂ hne
    let X₁ : Fin k → Fin 1 → Traceless2C := fun j => Classical.choose (hs₁.2 j)
    let X₂ : Fin k → Fin 1 → Traceless2C := fun j => Classical.choose (hs₂.2 j)
    have hX₁ : ∀ j, X₁ j ∈ Sol j (Real.sqrt s₁) := fun j => Classical.choose_spec (hs₁.2 j)
    have hX₂ : ∀ j, X₂ j ∈ Sol j (Real.sqrt s₂) := fun j => Classical.choose_spec (hs₂.2 j)
    refine ⟨Real.sqrt s₁, Real.sqrt s₂, X₁, X₂, hX₁, hX₂, ?_⟩
    rw [Real.sq_sqrt hs₁.1, Real.sq_sqrt hs₂.1]
    exact hne
  · intro s₀ hs₀_pos hFeas
    have hsqrt_pos : 0 < Real.sqrt s₀ := Real.sqrt_pos.mpr hs₀_pos
    have hs₀_mem : s₀ ∈ Feasible := by rw [hFeas]; rfl
    constructor
    · intro huniq j
      obtain ⟨x₀, hx₀⟩ := hs₀_mem.2 j
      refine ⟨x₀, hx₀, fun y hy => ?_⟩
      let X₁ : Fin k → Fin 1 → Traceless2C := fun i =>
        if h : i = j then y else Classical.choose (hs₀_mem.2 i)
      let X₂ : Fin k → Fin 1 → Traceless2C := fun i =>
        if h : i = j then x₀ else Classical.choose (hs₀_mem.2 i)
      have hX₁ : ∀ i, X₁ i ∈ Sol i (Real.sqrt s₀) := by
        intro i
        by_cases hi : i = j
        · subst hi
          have hite : X₁ i = y := by simp [X₁]
          rw [hite]
          exact hy
        · have hite : X₁ i = Classical.choose (hs₀_mem.2 i) := by simp [X₁, hi]
          rw [hite]
          exact Classical.choose_spec (hs₀_mem.2 i)
      have hX₂ : ∀ i, X₂ i ∈ Sol i (Real.sqrt s₀) := by
        intro i
        by_cases hi : i = j
        · subst hi
          have hite : X₂ i = x₀ := by simp [X₂]
          rw [hite]
          exact hx₀
        · have hite : X₂ i = Classical.choose (hs₀_mem.2 i) := by simp [X₂, hi]
          rw [hite]
          exact Classical.choose_spec (hs₀_mem.2 i)
      rcases huniq (Real.sqrt s₀) (Real.sqrt s₀) X₁ X₂ hX₁ hX₂ with ⟨_, hEq⟩ | ⟨hneg_t, _⟩
      · have hj := congrFun hEq j
        have hite1 : X₁ j = y := by simp [X₁]
        have hite2 : X₂ j = x₀ := by simp [X₂]
        rw [hite1, hite2] at hj
        exact hj
      · exfalso; linarith
    · intro hsol t₁ t₂ X₁ X₂ hX₁ hX₂
      have ht_mem : ∀ t (X : Fin k → Fin 1 → Traceless2C),
          (∀ j, X j ∈ Sol j t) → t ^ 2 = s₀ := by
        intro t X hX
        have hmem : t ^ 2 ∈ Feasible := by
          refine ⟨sq_nonneg t, fun j => ?_⟩
          rw [Real.sqrt_sq_eq_abs]
          by_cases ht : 0 ≤ t
          · rw [abs_of_nonneg ht]; exact ⟨X j, hX j⟩
          · have hlt : t < 0 := lt_of_not_ge ht
            rw [abs_of_neg hlt]
            exact ⟨negTuple (X j), (hsym j t (X j)).mp (hX j)⟩
        rw [hFeas] at hmem
        exact hmem
      have ht₁_sq := ht_mem t₁ X₁ hX₁
      have ht₂_sq := ht_mem t₂ X₂ hX₂
      have hpm : ∀ t, t ^ 2 = s₀ → t = Real.sqrt s₀ ∨ t = -Real.sqrt s₀ := by
        intro t hsq
        have hfact : (t - Real.sqrt s₀) * (t + Real.sqrt s₀) = 0 := by
          have hs := Real.sq_sqrt (le_of_lt hs₀_pos)
          linear_combination hsq - hs
        rcases mul_eq_zero.mp hfact with h | h
        · left; linear_combination h
        · right; linear_combination h
      have hneg_neg : ∀ (u : Fin 1 → Traceless2C), negTuple (negTuple u) = u := by
        intro u; funext f; unfold negTuple Traceless2C.neg; ext <;> ring
      have heq_at_sqrt : ∀ (t : ℝ) (X : Fin k → Fin 1 → Traceless2C),
          (∀ j, X j ∈ Sol j t) → t ^ 2 = s₀ →
          (t = Real.sqrt s₀ → ∀ j, X j = Classical.choose (hsol j)) ∧
          (t = -Real.sqrt s₀ → ∀ j, X j = negTuple (Classical.choose (hsol j))) := by
        intro t X hX hsq
        constructor
        · intro ht_eq j
          subst ht_eq
          exact (Classical.choose_spec (hsol j)).2 (X j) (hX j)
        · intro ht_eq j
          have hneg_mem : negTuple (X j) ∈ Sol j (Real.sqrt s₀) := by
            have h1 := (hsym j t (X j)).mp (hX j)
            rw [ht_eq, neg_neg] at h1
            exact h1
          have huniq_j := (Classical.choose_spec (hsol j)).2 (negTuple (X j)) hneg_mem
          have hres := congrArg negTuple huniq_j
          rw [hneg_neg] at hres
          exact hres
      rcases hpm t₁ ht₁_sq with ht1 | ht1 <;> rcases hpm t₂ ht₂_sq with ht2 | ht2
      · left
        refine ⟨ht1.trans ht2.symm, funext fun j => ?_⟩
        rw [(heq_at_sqrt t₁ X₁ hX₁ ht₁_sq).1 ht1 j, (heq_at_sqrt t₂ X₂ hX₂ ht₂_sq).1 ht2 j]
      · right
        refine ⟨by linarith, fun j => ?_⟩
        rw [(heq_at_sqrt t₁ X₁ hX₁ ht₁_sq).1 ht1 j, (heq_at_sqrt t₂ X₂ hX₂ ht₂_sq).2 ht2 j,
          hneg_neg]
      · right
        refine ⟨by linarith, fun j => ?_⟩
        rw [(heq_at_sqrt t₁ X₁ hX₁ ht₁_sq).2 ht1 j, (heq_at_sqrt t₂ X₂ hX₂ ht₂_sq).1 ht2 j]
      · left
        refine ⟨ht1.trans ht2.symm, funext fun j => ?_⟩
        rw [(heq_at_sqrt t₁ X₁ hX₁ ht₁_sq).2 ht1 j, (heq_at_sqrt t₂ X₂ hX₂ ht₂_sq).2 ht2 j]
  · intro hk hFeas
    have h0_mem : (0 : ℝ) ∈ Feasible := by rw [hFeas]; rfl
    have hsqrt0 : Real.sqrt 0 = 0 := Real.sqrt_zero
    have ht_zero : ∀ t (X : Fin k → Fin 1 → Traceless2C), (∀ j, X j ∈ Sol j t) → t = 0 := by
      intro t X hX
      have hmem : t ^ 2 ∈ Feasible := by
        refine ⟨sq_nonneg t, fun j => ?_⟩
        rw [Real.sqrt_sq_eq_abs]
        by_cases ht : 0 ≤ t
        · rw [abs_of_nonneg ht]; exact ⟨X j, hX j⟩
        · have hlt : t < 0 := lt_of_not_ge ht
          rw [abs_of_neg hlt]
          exact ⟨negTuple (X j), (hsym j t (X j)).mp (hX j)⟩
      rw [hFeas] at hmem
      exact sq_eq_zero_iff.mp hmem
    have hneg_neg : ∀ (u : Fin 1 → Traceless2C), negTuple (negTuple u) = u := by
      intro u; funext f; unfold negTuple Traceless2C.neg; ext <;> ring
    constructor
    · intro huniq
      have hk1 : k = 1 := by
        by_contra hk_ne
        have hk_ge2 : 2 ≤ k := by omega
        let j0 : Fin k := ⟨0, hk⟩
        let j1 : Fin k := ⟨1, hk_ge2⟩
        have hj01 : j0 ≠ j1 := by
          intro h
          exact Nat.zero_ne_one (congrArg Fin.val h)
        have h0sol : ∀ j : Fin k, ∃ x, x ∈ Sol j 0 := fun j => by
          have h := h0_mem.2 j
          rwa [hsqrt0] at h
        let X₁ : Fin k → Fin 1 → Traceless2C := fun j => Classical.choose (h0sol j)
        let X₂ : Fin k → Fin 1 → Traceless2C := fun j =>
          if j = j0 then negTuple (X₁ j0) else X₁ j
        have hX₁ : ∀ j, X₁ j ∈ Sol j 0 := fun j => Classical.choose_spec (h0sol j)
        have hX₂ : ∀ j, X₂ j ∈ Sol j 0 := by
          intro j
          by_cases hj : j = j0
          · rw [hj]
            have hite : X₂ j0 = negTuple (X₁ j0) := by simp [X₂]
            rw [hite]
            have h1 := (hsym j0 0 (X₁ j0)).mp (hX₁ j0)
            rwa [neg_zero] at h1
          · have hite : X₂ j = X₁ j := by simp [X₂, hj]
            rw [hite]
            exact hX₁ j
        rcases huniq 0 0 X₁ X₂ hX₁ hX₂ with ⟨_, hEq⟩ | ⟨_, hneg_all⟩
        · have hj := congrFun hEq j0
          have hite : X₂ j0 = negTuple (X₁ j0) := by simp [X₂]
          rw [hite] at hj
          exact hnonneg_neg j0 (X₁ j0) (hX₁ j0) hj.symm
        · have hj := hneg_all j1
          have hite : X₂ j1 = X₁ j1 := by simp [X₂, hj01.symm]
          rw [hite] at hj
          exact hnonneg_neg j1 (X₁ j1) (hX₁ j1) hj.symm
      refine ⟨hk1, fun j => ?_⟩
      have hex := h0_mem.2 j
      rw [hsqrt0] at hex
      obtain ⟨x₀, hx₀⟩ := hex
      refine ⟨x₀, hx₀, fun y hy => ?_⟩
      let X₁ : Fin k → Fin 1 → Traceless2C := fun _ => y
      let X₂ : Fin k → Fin 1 → Traceless2C := fun _ => x₀
      have hj_eq : ∀ j' : Fin k, j' = j := fun j' => Fin.ext (by omega)
      rcases huniq 0 0 X₁ X₂ (fun j' => by rw [hj_eq j']; exact hy)
          (fun j' => by rw [hj_eq j']; exact hx₀) with ⟨_, hEq⟩ | ⟨_, hneg_all⟩
      · left; exact congrFun hEq j
      · right; exact hneg_all j
    · rintro ⟨hk1, hpair⟩ t₁ t₂ X₁ X₂ hX₁ hX₂
      have ht1 := ht_zero t₁ X₁ hX₁
      have ht2 := ht_zero t₂ X₂ hX₂
      subst ht1; subst ht2
      have hk_uniq : ∀ i j : Fin k, i = j := by
        intro i j
        ext
        omega
      let j0 : Fin k := ⟨0, hk⟩
      obtain ⟨x₀, _, hx₀_uniq⟩ := hpair j0
      have hc1 := hx₀_uniq (X₁ j0) (hX₁ j0)
      have hc2 := hx₀_uniq (X₂ j0) (hX₂ j0)
      rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2
      · left; refine ⟨rfl, funext fun j => ?_⟩; rw [hk_uniq j j0, h1, h2]
      · right; refine ⟨by ring, fun j => ?_⟩; rw [hk_uniq j j0, h1, h2, hneg_neg]
      · right; refine ⟨by ring, fun j => ?_⟩; rw [hk_uniq j j0, h1, h2]
      · left; refine ⟨rfl, funext fun j => ?_⟩; rw [hk_uniq j j0, h1, h2]

/-- **Claim I11 (Equation 55, Unique CAF-Tree Identification under H6)**: Unlike the
unconstrained I10 model where every CAF tree is ambiguous, the 3-node CAF tree
`L₀₁ = (1, 0; -2i, 1), L₀₂ = (1, i; 0, 1)` identifies `t² = 1` and determines all matrices
uniquely up to the single global sign `±1`. -/
theorem i11_caf_tree_identifiable :
    let L₀₁ : Fin 2 → Fin 2 → ℂ := mat2C 1 0 (-2 * Complex.I) 1
    let L₀₂ : Fin 2 → Fin 2 → ℂ := mat2C 1 Complex.I 0 1
    let edges : List (PairEdge 3) := [⟨0, 1, L₀₁⟩, ⟨0, 2, L₀₂⟩]
    let Tpos : Fin 3 → Traceless2C
      | 0 => ⟨Complex.I, 1, 2⟩
      | 1 => ⟨Complex.I, 1, 2⟩
      | 2 => ⟨Complex.I, 3, 2 / 3⟩
    IsCompatibleTuple edges Tpos ∧ IsOnePortTuple 1 Tpos ∧
    (∀ (t : ℝ) (T : Fin 3 → Traceless2C),
      IsCompatibleTuple edges T → IsOnePortTuple t T →
      (t = 1 ∧ T = Tpos) ∨ (t = -1 ∧ T = negTuple Tpos)) := by
  intro L₀₁ L₀₂ edges Tpos
  have hint_check : ∀ (t : ℝ) (b c : ℂ),
      let T₀ : Traceless2C := ⟨Complex.I * (t : ℂ), b, c⟩
      (∃ T₁ T₂ : Traceless2C, (T₁.p = Complex.I * (t : ℂ) ∧ T₂.p = Complex.I * (t : ℂ)) ∧
        Intertwines (fun (f : Fin 3) => if f = 0 then T₀ else if f = 1 then T₁ else T₂)
          ⟨0, 1, L₀₁⟩ ∧
        Intertwines (fun (f : Fin 3) => if f = 0 then T₀ else if f = 1 then T₁ else T₂)
          ⟨0, 2, L₀₂⟩) →
      b = (t : ℂ) ∧ c = 2 * (t : ℂ) := by
    intro t b c T₀ ⟨T₁, T₂, ⟨hp1, hp2⟩, h01, h02⟩
    have h0_ite : ∀ (x y z : Traceless2C),
        (if (0 : Fin 3) = 0 then x else if (0 : Fin 3) = 1 then y else z) = x := fun _ _ _ => rfl
    have h1_ite : ∀ (x y z : Traceless2C),
        (if (1 : Fin 3) = 0 then x else if (1 : Fin 3) = 1 then y else z) = y := fun _ _ _ => rfl
    have h2_ite : ∀ (x y z : Traceless2C),
        (if (2 : Fin 3) = 0 then x else if (2 : Fin 3) = 1 then y else z) = z := fun _ _ _ => rfl
    unfold Intertwines at h01 h02
    rw [mat2C_eq_iff] at h01 h02
    unfold cMatMul adjoint2C Traceless2C.toMat mat2C at h01 h02
    rw [h0_ite, h1_ite] at h01
    rw [h0_ite, h2_ite] at h02
    dsimp only [L₀₁, T₀] at h01
    dsimp only [L₀₂, T₀] at h02
    simp only [Fin.sum_univ_two, Fin.isValue, hp1, hp2, map_mul, Complex.conj_I,
      Complex.conj_ofReal] at h01 h02
    have h01_00 := h01.1
    have h02_00 := h02.1
    have hb_eq : b = (t : ℂ) := by
      have hsub : 2 * Complex.I * b = 2 * Complex.I * (t : ℂ) := by
        linear_combination -h01_00
      exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) Complex.I_ne_zero) hsub
    have hc_eq : c = 2 * (t : ℂ) := by
      have hsub : Complex.I * c = 2 * Complex.I * (t : ℂ) := by
        linear_combination h02_00
      exact mul_left_cancel₀ Complex.I_ne_zero (by linear_combination hsub)
    exact ⟨hb_eq, hc_eq⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro f
    rcases f with ⟨_ | _ | _ | k, hk⟩
    · unfold Tpos Traceless2C.q; rw [Complex.I_sq]; ring
    · unfold Tpos Traceless2C.q; rw [Complex.I_sq]; ring
    · unfold Tpos Traceless2C.q; rw [Complex.I_sq]; ring
    · omega
  · have hTp0 : Tpos 0 = ⟨Complex.I, 1, 2⟩ := rfl
    have hTp1 : Tpos 1 = ⟨Complex.I, 1, 2⟩ := rfl
    have hTp2 : Tpos 2 = ⟨Complex.I, 3, 2 / 3⟩ := rfl
    intro e he
    simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · unfold Intertwines; rw [mat2C_eq_iff]
      unfold cMatMul adjoint2C Traceless2C.toMat mat2C
      dsimp only [L₀₁]
      rw [hTp0, hTp1]
      simp only [Fin.sum_univ_two, Fin.isValue, Complex.conj_I, map_neg, map_one, map_ofNat]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    · unfold Intertwines; rw [mat2C_eq_iff]
      unfold cMatMul adjoint2C Traceless2C.toMat mat2C
      dsimp only [L₀₂]
      rw [hTp0, hTp2]
      simp only [Fin.sum_univ_two, Fin.isValue, Complex.conj_I, map_neg, map_div₀, map_ofNat]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · intro f
    rcases f with ⟨_ | _ | _ | k, hk⟩ <;> simp only [Tpos, Complex.ofReal_one, mul_one]
    omega
  · intro t T hcomp hport
    have h01 := hcomp.2 ⟨0, 1, L₀₁⟩ (by simp [edges])
    have h02 := hcomp.2 ⟨0, 2, L₀₂⟩ (by simp [edges])
    have hbc := hint_check t (T 0).b (T 0).c ⟨T 1, T 2, ⟨hport 1, hport 2⟩, ?_, ?_⟩
    · have hq0 := hcomp.1 0
      unfold Traceless2C.q at hq0
      rw [hport 0, hbc.1, hbc.2] at hq0
      have ht_sq : (t : ℂ) ^ 2 = 1 := by
        have hI2 : (Complex.I * (t : ℂ)) ^ 2 = -((t : ℂ) ^ 2) := by
          calc
            (Complex.I * (t : ℂ)) ^ 2 = Complex.I ^ 2 * (t : ℂ) ^ 2 := by ring
            _ = -1 * (t : ℂ) ^ 2 := by rw [Complex.I_sq]
            _ = -((t : ℂ) ^ 2) := by ring
        linear_combination hq0 - hI2
      have ht_sq_r : t ^ 2 = 1 := by
        have hre := congrArg Complex.re ht_sq
        simp only [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero, Complex.one_re] at hre
        rw [← sq] at hre
        exact hre
      have ht_pm : t = 1 ∨ t = -1 := by
        have hfact : (t - 1) * (t + 1) = 0 := by linear_combination ht_sq_r
        rcases mul_eq_zero.mp hfact with h | h
        · left; linear_combination h
        · right; linear_combination h
      have hsolve12 : ∀ s : ℝ, (s = 1 ∨ s = -1) → t = s →
          (T 0 = ⟨Complex.I * (s : ℂ), (s : ℂ), 2 * (s : ℂ)⟩ ∧
           T 1 = ⟨Complex.I * (s : ℂ), (s : ℂ), 2 * (s : ℂ)⟩ ∧
           T 2 = ⟨Complex.I * (s : ℂ), 3 * (s : ℂ), 2 / 3 * (s : ℂ)⟩) := by
        intro s hs hts
        subst t
        have hs2 : (s : ℂ) ^ 2 = 1 := by
          rcases hs with rfl | rfl <;> push_cast <;> ring
        have hT0 : T 0 = ⟨Complex.I * (s : ℂ), (s : ℂ), 2 * (s : ℂ)⟩ := by
          ext
          · exact hport 0
          · exact hbc.1
          · exact hbc.2
        unfold Intertwines at h01 h02
        rw [hT0, mat2C_eq_iff] at h01 h02
        unfold cMatMul adjoint2C Traceless2C.toMat mat2C at h01 h02
        dsimp only [L₀₁] at h01
        dsimp only [L₀₂] at h02
        simp only [Fin.sum_univ_two, Fin.isValue, hport 1, hport 2, map_mul, Complex.conj_I,
          Complex.conj_ofReal] at h01 h02
        have hss : ∀ z : ℂ, starRingEnd ℂ (starRingEnd ℂ z) = z := fun z =>
          Complex.ext (by simp) (by simp)
        have hb1 : (T 1).b = (s : ℂ) := by
          have hc := congrArg (starRingEnd ℂ) h01.2.1
          rw [map_add, map_mul, map_mul, map_neg, map_mul, map_one, Complex.conj_ofReal,
            Complex.conj_I, hss] at hc
          have hI2 : (s : ℂ) - Complex.I * (-(2 * Complex.I)) * (s : ℂ) =
              -(s : ℂ) := by
            calc
              (s : ℂ) - Complex.I * (-(2 * Complex.I)) * (s : ℂ)
                  = (s : ℂ) + 2 * Complex.I ^ 2 * (s : ℂ) := by ring
              _ = (s : ℂ) + 2 * (-1) * (s : ℂ) := by rw [Complex.I_sq]
              _ = -(s : ℂ) := by ring
          linear_combination hc - hI2
        have hc1 : (T 1).c = 2 * (s : ℂ) := by
          have hq1 := hcomp.1 1
          unfold Traceless2C.q at hq1
          rw [hport 1, hb1] at hq1
          have hmul : (s : ℂ) * (T 1).c = 2 * (s : ℂ) ^ 2 := by
            have hI2 : (Complex.I * (s : ℂ)) ^ 2 = -(s : ℂ) ^ 2 := by
              calc
                (Complex.I * (s : ℂ)) ^ 2 = Complex.I ^ 2 * (s : ℂ) ^ 2 := by ring
                _ = -1 * (s : ℂ) ^ 2 := by rw [Complex.I_sq]
                _ = -(s : ℂ) ^ 2 := by ring
            linear_combination hq1 - hI2 + hs2
          have hs_ne : (s : ℂ) ≠ 0 := by
            rcases hs with rfl | rfl <;> norm_num
          exact mul_left_cancel₀ hs_ne (by linear_combination hmul)
        have hc2 : (T 2).c = 2 / 3 * (s : ℂ) := by
          have hlin : starRingEnd ℂ (T 2).b = (s : ℂ) + 2 * Complex.I * (-Complex.I * (s : ℂ)) := by
            linear_combination h02.2.1
          have hb2_val : (T 2).b = 3 * (s : ℂ) := by
            have hconj := congrArg (starRingEnd ℂ) hlin
            rw [hss, map_add, Complex.conj_ofReal, map_mul, map_mul, map_ofNat, Complex.conj_I,
              map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal] at hconj
            calc
              (T 2).b = (s : ℂ) - 2 * Complex.I ^ 2 * (s : ℂ) := by linear_combination hconj
              _ = (s : ℂ) - 2 * (-1) * (s : ℂ) := by rw [Complex.I_sq]
              _ = 3 * (s : ℂ) := by ring
          have hq2 := hcomp.1 2
          unfold Traceless2C.q at hq2
          rw [hport 2, hb2_val] at hq2
          have hs_ne : (s : ℂ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
          have hmul2 : 3 * (s : ℂ) * (T 2).c = 2 * (s : ℂ) ^ 2 := by
            have hI2 : (Complex.I * (s : ℂ)) ^ 2 = -(s : ℂ) ^ 2 := by
              calc
                (Complex.I * (s : ℂ)) ^ 2 = Complex.I ^ 2 * (s : ℂ) ^ 2 := by ring
                _ = -1 * (s : ℂ) ^ 2 := by rw [Complex.I_sq]
                _ = -(s : ℂ) ^ 2 := by ring
            linear_combination hq2 - hI2 + hs2
          have h3s : 3 * (s : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hs_ne
          exact mul_left_cancel₀ h3s (by linear_combination hmul2)
        have hb2 : (T 2).b = 3 * (s : ℂ) := by
          have hq2 := hcomp.1 2
          unfold Traceless2C.q at hq2
          rw [hport 2, hc2] at hq2
          have hs_ne : (s : ℂ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
          have hI2 : (Complex.I * (s : ℂ)) ^ 2 = -(s : ℂ) ^ 2 := by
            calc
              (Complex.I * (s : ℂ)) ^ 2 = Complex.I ^ 2 * (s : ℂ) ^ 2 := by ring
              _ = -1 * (s : ℂ) ^ 2 := by rw [Complex.I_sq]
              _ = -(s : ℂ) ^ 2 := by ring
          have hmul : (T 2).b * (2 / 3 * (s : ℂ)) = 2 * (s : ℂ) ^ 2 := by
            linear_combination hq2 - hI2 + hs2
          have h23s : 2 / 3 * (s : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hs_ne
          exact mul_left_cancel₀ h23s (by linear_combination hmul)
        refine ⟨hT0, ?_, ?_⟩
        · ext <;> [exact hport 1; exact hb1; exact hc1]
        · ext <;> [exact hport 2; exact hb2; exact hc2]
      rcases ht_pm with h1 | hm1
      · left
        obtain ⟨h0, h1', h2'⟩ := hsolve12 1 (Or.inl rfl) h1
        refine ⟨h1, funext fun f => ?_⟩
        have hf : f = 0 ∨ f = 1 ∨ f = 2 := by omega
        rcases hf with rfl | rfl | rfl
        · rw [h0]; simp only [Tpos, Complex.ofReal_one, mul_one]
        · rw [h1']; simp only [Tpos, Complex.ofReal_one, mul_one]
        · rw [h2']; simp only [Tpos, Complex.ofReal_one, mul_one]
      · right
        obtain ⟨h0, h1', h2'⟩ := hsolve12 (-1) (Or.inr rfl) hm1
        refine ⟨hm1, funext fun f => ?_⟩
        have hf : f = 0 ∨ f = 1 ∨ f = 2 := by omega
        rcases hf with rfl | rfl | rfl
        · rw [h0]; unfold negTuple Tpos Traceless2C.neg; ext <;> push_cast <;> ring
        · rw [h1']; unfold negTuple Tpos Traceless2C.neg; ext <;> push_cast <;> ring
        · rw [h2']; unfold negTuple Tpos Traceless2C.neg; ext <;> push_cast <;> ring
    · have hTfun : (fun f : Fin 3 =>
          if f = 0 then (⟨Complex.I * (t : ℂ), (T 0).b, (T 0).c⟩ : Traceless2C)
          else if f = 1 then T 1 else T 2) = T := by
        have h0T : T 0 = ⟨Complex.I * (t : ℂ), (T 0).b, (T 0).c⟩ := by
          ext <;> [exact hport 0; rfl; rfl]
        funext f; rcases f with ⟨_ | _ | _ | k, hk⟩
        · exact h0T.symm
        · rfl
        · rfl
        · omega
      rw [hTfun]; exact h01
    · have hTfun : (fun f : Fin 3 =>
          if f = 0 then (⟨Complex.I * (t : ℂ), (T 0).b, (T 0).c⟩ : Traceless2C)
          else if f = 1 then T 1 else T 2) = T := by
        have h0T : T 0 = ⟨Complex.I * (t : ℂ), (T 0).b, (T 0).c⟩ := by
          ext <;> [exact hport 0; rfl; rfl]
        funext f; rcases f with ⟨_ | _ | _ | k, hk⟩
        · exact h0T.symm
        · rfl
        · rfl
        · omega
      rw [hTfun]; exact h02

end ClaimI11

/-! ## Section 6: Claim I12 — Quantitative Stability and Double-Root Obstruction -/

section ClaimI12

/-- Euclidean triangle inequality `‖x + y‖₂ ≤ ‖x‖₂ + ‖y‖₂` on `Fin d → ℝ`. -/
lemma vecNorm_add_le {d : ℕ} (x y : Fin d → ℝ) :
    vecNorm (fun i => x i + y i) ≤ vecNorm x + vecNorm y := by
  have hsq : vecSqNorm (fun i => x i + y i) ≤ (vecNorm x + vecNorm y) ^ 2 := by
    have hexp : vecSqNorm (fun i => x i + y i) =
        vecSqNorm x + 2 * dotProd x y + vecSqNorm y := by
      unfold vecSqNorm dotProd
      have h1 : ∀ i : Fin d, (x i + y i) ^ 2 = x i ^ 2 + 2 * (x i * y i) + y i ^ 2 := fun i =>
        by ring
      simp only [h1, Finset.sum_add_distrib, Finset.mul_sum]
    have hcs := dotProd_le_vecNorm_mul x y
    have hx := Real.sq_sqrt (vecSqNorm_nonneg x)
    have hy := Real.sq_sqrt (vecSqNorm_nonneg y)
    unfold vecNorm at hcs ⊢
    nlinarith
  have hroot := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (add_nonneg (vecNorm_nonneg x) (vecNorm_nonneg y))] at hroot

/-- Euclidean vector norm of `(-v)` equals `vecNorm v`. -/
lemma vecNorm_neg {d : ℕ} (v : Fin d → ℝ) :
    vecNorm (fun i => -v i) = vecNorm v := by
  unfold vecNorm vecSqNorm
  simp only [neg_sq]

/-- Euclidean triangle inequality for differences `‖x - y‖₂ ≤ ‖x‖₂ + ‖y‖₂`. -/
lemma vecNorm_sub_le {d : ℕ} (x y : Fin d → ℝ) :
    vecNorm (fun i => x i - y i) ≤ vecNorm x + vecNorm y := by
  have h1 : (fun i => x i - y i) = (fun i => x i + (-y i)) := by
    funext i; ring
  rw [h1]
  have h2 := vecNorm_add_le x (fun i => -y i)
  rwa [vecNorm_neg] at h2

/-- Isometric 8-real-coordinate embedding of `Traceless2C`. -/
def toVec8 (T : Traceless2C) : Fin 8 → ℝ
  | 0 => T.p.re
  | 1 => T.p.im
  | 2 => T.p.re
  | 3 => T.p.im
  | 4 => T.b.re
  | 5 => T.b.im
  | 6 => T.c.re
  | 7 => T.c.im

lemma vecSqNorm_toVec8 (T : Traceless2C) : vecSqNorm (toVec8 T) = T.frobSq := by
  unfold vecSqNorm toVec8 Traceless2C.frobSq
  rw [Fin.sum_univ_eight]
  simp only [Complex.normSq_apply]
  ring

lemma toVec8_sub (Y X : Traceless2C) :
    toVec8 ⟨Y.p - X.p, Y.b - X.b, Y.c - X.c⟩ = fun i => toVec8 Y i - toVec8 X i := by
  funext i
  rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | k, hk⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

lemma toVec8_add (X Y : Traceless2C) :
    toVec8 ⟨X.p + Y.p, X.b + Y.b, X.c + Y.c⟩ = fun i => toVec8 X i + toVec8 Y i := by
  funext i
  rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | k, hk⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

/-- **Claim I12 (Quadratic Variation Bound)**: For trace-free `X, Y`, if `‖X‖_F ≤ M` and
`‖Y - X‖_F ≤ e`, then `‖Y.q - X.q‖ ≤ (2 M + e) e`. -/
lemma q_sub_abs_le (X Y : Traceless2C) (M e : ℝ)
    (hX : X.frobSq ≤ M ^ 2) (hM : 0 ≤ M)
    (hdiff : frobSq2C (fun i j => Y.toMat i j - X.toMat i j) ≤ e ^ 2) (he : 0 ≤ e) :
    ‖Y.q - X.q‖ ≤ (2 * M + e) * e := by
  let D : Traceless2C := ⟨Y.p - X.p, Y.b - X.b, Y.c - X.c⟩
  let S : Traceless2C := ⟨X.p + Y.p, X.b + Y.b, X.c + Y.c⟩
  have hD_frob : D.frobSq = frobSq2C (fun i j => Y.toMat i j - X.toMat i j) := by
    unfold D Traceless2C.frobSq frobSq2C Traceless2C.toMat mat2C
    dsimp only
    have hneg : -Y.p - -X.p = -(Y.p - X.p) := by ring
    rw [hneg, Complex.normSq_neg]
    ring
  have hD_norm : vecNorm (toVec8 D) ≤ e := by
    unfold vecNorm
    rw [vecSqNorm_toVec8, hD_frob]
    exact (Real.sqrt_le_iff.mpr ⟨he, hdiff⟩)
  have hX_norm : vecNorm (toVec8 X) ≤ M := by
    unfold vecNorm
    rw [vecSqNorm_toVec8]
    exact (Real.sqrt_le_iff.mpr ⟨hM, hX⟩)
  have hY_norm : vecNorm (toVec8 Y) ≤ M + e := by
    have hYeq : toVec8 Y = fun i => toVec8 X i + toVec8 D i := by
      funext i
      have := congrFun (toVec8_sub Y X) i
      linarith
    rw [hYeq]
    exact (vecNorm_add_le (toVec8 X) (toVec8 D)).trans (add_le_add hX_norm hD_norm)
  have hS_norm : vecNorm (toVec8 S) ≤ 2 * M + e := by
    have hSeq : toVec8 S = fun i => toVec8 X i + toVec8 Y i := toVec8_add X Y
    rw [hSeq]
    exact (vecNorm_add_le (toVec8 X) (toVec8 Y)).trans (by linarith)
  have hq_id : Y.q - X.q =
      D.p * S.p + (D.b * S.c + S.b * D.c) / 2 := by
    unfold D S Traceless2C.q
    ring
  have hnorm_tri : ‖Y.q - X.q‖ ≤
      ‖D.p‖ * ‖S.p‖ + (‖D.b‖ * ‖S.c‖ + ‖S.b‖ * ‖D.c‖) / 2 := by
    rw [hq_id]
    have h1 := norm_add_le (D.p * S.p) ((D.b * S.c + S.b * D.c) / 2)
    have h2 : ‖(D.b * S.c + S.b * D.c) / 2‖ ≤ (‖D.b‖ * ‖S.c‖ + ‖S.b‖ * ‖D.c‖) / 2 := by
      rw [norm_div, Complex.norm_ofNat]
      exact div_le_div_of_nonneg_right
        ((norm_add_le (D.b * S.c) (S.b * D.c)).trans (by rw [norm_mul, norm_mul]))
        (by positivity)
    rw [norm_mul] at h1
    linarith
  let a4 : Fin 4 → ℝ
    | 0 => ‖D.p‖
    | 1 => ‖D.p‖
    | 2 => ‖D.b‖
    | 3 => ‖D.c‖
  let b4 : Fin 4 → ℝ
    | 0 => ‖S.p‖ / 2
    | 1 => ‖S.p‖ / 2
    | 2 => ‖S.c‖ / 2
    | 3 => ‖S.b‖ / 2
  have ha4_sq : vecSqNorm a4 = D.frobSq := by
    unfold vecSqNorm a4 Traceless2C.frobSq
    rw [Fin.sum_univ_four]
    simp only [Complex.sq_norm]
    ring
  have hb4_sq : vecSqNorm b4 = S.frobSq / 4 := by
    unfold vecSqNorm b4 Traceless2C.frobSq
    rw [Fin.sum_univ_four]
    simp only [div_pow, Complex.sq_norm]
    ring
  have ha4_norm : vecNorm a4 = vecNorm (toVec8 D) := by
    unfold vecNorm
    rw [ha4_sq, vecSqNorm_toVec8]
  have hb4_norm : vecNorm b4 = vecNorm (toVec8 S) / 2 := by
    have hS_nn : 0 ≤ S.frobSq := by
      rw [← vecSqNorm_toVec8]
      exact vecSqNorm_nonneg _
    have h4eq : (4 : ℝ) = 2 ^ 2 := by norm_num
    unfold vecNorm
    rw [hb4_sq, vecSqNorm_toVec8, Real.sqrt_div hS_nn, h4eq, Real.sqrt_sq zero_le_two]
  have hdot : dotProd a4 b4 =
      ‖D.p‖ * ‖S.p‖ + (‖D.b‖ * ‖S.c‖ + ‖S.b‖ * ‖D.c‖) / 2 := by
    unfold dotProd a4 b4
    rw [Fin.sum_univ_four]
    ring
  have hcs := dotProd_le_vecNorm_mul a4 b4
  rw [hdot, ha4_norm, hb4_norm] at hcs
  have hhalf_le : vecNorm (toVec8 D) * (vecNorm (toVec8 S) / 2) ≤ (2 * M + e) * e := by
    have h1 : vecNorm (toVec8 D) * (vecNorm (toVec8 S) / 2) ≤ e * ((2 * M + e) / 2) := by
      exact mul_le_mul hD_norm (div_le_div_of_nonneg_right hS_norm zero_le_two)
        (div_nonneg (vecNorm_nonneg _) zero_le_two) he
    have h2 : 0 ≤ e * (2 * M + e) := mul_nonneg he (by linarith)
    linarith
  linarith

/-- **Claim I12 (Parameter Error Bound)**: If `0 < s₀`, `0 ≤ t_V`, and `|t_V² - s₀| ≤ s₀ * a`,
then `|t_V - √s₀| ≤ √s₀ * a`. -/
lemma i12_parameter_error_bound (s₀ t_V a : ℝ) (hs₀ : 0 < s₀) (ht : 0 ≤ t_V)
    (hsq : |t_V ^ 2 - s₀| ≤ s₀ * a) :
    |t_V - Real.sqrt s₀| ≤ Real.sqrt s₀ * a := by
  have hrt_pos : 0 < Real.sqrt s₀ := Real.sqrt_pos.mpr hs₀
  have hsum_pos : 0 < t_V + Real.sqrt s₀ := by linarith
  have hprod : |t_V - Real.sqrt s₀| * (t_V + Real.sqrt s₀) = |t_V ^ 2 - s₀| := by
    have h1 : t_V ^ 2 - s₀ = (t_V - Real.sqrt s₀) * (t_V + Real.sqrt s₀) := by
      have hs := Real.sq_sqrt (le_of_lt hs₀)
      linear_combination hs
    rw [h1, abs_mul, abs_of_pos hsum_pos]
  have hle : |t_V - Real.sqrt s₀| * Real.sqrt s₀ ≤ Real.sqrt s₀ * (Real.sqrt s₀ * a) := by
    have hmul : |t_V - Real.sqrt s₀| * Real.sqrt s₀ ≤ |t_V - Real.sqrt s₀| * (t_V + Real.sqrt s₀) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have hs : Real.sqrt s₀ * Real.sqrt s₀ = s₀ := Real.mul_self_sqrt (le_of_lt hs₀)
    calc
      |t_V - Real.sqrt s₀| * Real.sqrt s₀ ≤ |t_V ^ 2 - s₀| := by linarith [hprod]
      _ ≤ s₀ * a := hsq
      _ = Real.sqrt s₀ * (Real.sqrt s₀ * a) := by rw [← mul_assoc, hs]
  exact (mul_le_mul_iff_right₀ hrt_pos).mp (by linarith)

/-- **Claim I12 (Equations 56-57, Quantitative Stability Bounds)**: Combines orthogonal
kernel projection error `e = (r + 2 M δ) / σ`, parameter shift error `E = e + √s₀ a ‖D‖`,
and fiber coordinate bounds giving `O(r + 2 M δ)` stability for regular fibers (linear or
simple `s₀ = 0` roots) and `O(√(r + 2 M δ))` stability for double-root or definite zero fibers. -/
theorem i12_quantitative_stability_bounds :
    (∀ (M r δ σ : ℝ), 0 ≤ M → 0 ≤ r → 0 ≤ δ → 0 < σ →
      ∀ (X V : Traceless2C), X.frobSq ≤ M ^ 2 →
      frobSq2C (fun i j => V.toMat i j - X.toMat i j) ≤ ((r + 2 * M * δ) / σ) ^ 2 →
      X.q = 1 →
      let e := (r + 2 * M * δ) / σ
      ‖V.q - 1‖ ≤ (2 * M + e) * e) ∧
    (∀ (lam nu z z₀ : ℂ) (A : ℝ), lam ≠ 0 → lam * z₀ = nu → ‖lam * z - nu‖ ≤ A →
      ‖z - z₀‖ ≤ A / ‖lam‖) ∧
    (∀ (v w z z₀ : ℂ) (A : ℝ), v * w ≠ 0 → 0 ≤ A → ‖v * w * (z - z₀) ^ 2‖ ≤ A →
      ‖z - z₀‖ ≤ Real.sqrt (A / ‖v * w‖)) ∧
    (∀ (lam z z₀ : ℂ) (A : ℝ), lam ≠ 0 → lam * z₀ ^ 2 = 1 →
      ‖lam * z ^ 2 - 1‖ ≤ A → ‖z₀‖ ≤ ‖z + z₀‖ →
      ‖z - z₀‖ ≤ A / Real.sqrt ‖lam‖) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M r δ σ hM hr hδ hσ X V hX hdiff hXq e
    have he_nn : 0 ≤ e := div_nonneg (by positivity) (le_of_lt hσ)
    have hq := q_sub_abs_le X V M e hX hM hdiff he_nn
    rwa [hXq] at hq
  · intro lam nu z z₀ A hlam hroot hres
    have hfac : lam * (z - z₀) = lam * z - nu := by rw [← hroot]; ring
    rw [← hfac, norm_mul] at hres
    have hnorm_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
    exact (le_div_iff₀ hnorm_pos).mpr (by linarith)
  · intro v w z z₀ A hvw hA hres
    rw [norm_mul, norm_pow] at hres
    have hnorm_pos : 0 < ‖v * w‖ := norm_pos_iff.mpr hvw
    have hsq : ‖z - z₀‖ ^ 2 ≤ A / ‖v * w‖ := by
      exact (le_div_iff₀ hnorm_pos).mpr (by linarith)
    have hrt := Real.le_sqrt_of_sq_le hsq
    exact hrt
  · intro lam z z₀ A hlam hroot hres hclose
    have hfac : lam * (z - z₀) * (z + z₀) = lam * z ^ 2 - 1 := by
      linear_combination -hroot
    rw [← hfac, norm_mul, norm_mul] at hres
    have hnorm_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
    have hz0_sq : ‖lam‖ * ‖z₀‖ ^ 2 = 1 := by
      have h1 := congrArg norm hroot
      rw [norm_mul, norm_pow, norm_one] at h1
      exact h1
    have hz0_val : ‖z₀‖ = 1 / Real.sqrt ‖lam‖ := by
      have hz0_pos : 0 < ‖z₀‖ := by
        by_contra hle
        have h0 : ‖z₀‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
        rw [h0] at hz0_sq
        norm_num at hz0_sq
      have hsq : ‖z₀‖ ^ 2 = (1 / Real.sqrt ‖lam‖) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hnorm_pos)]
        field_simp [hnorm_pos.ne']
        linear_combination hz0_sq
      have hrt := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hrt
    have hrt_pos : 0 < Real.sqrt ‖lam‖ := Real.sqrt_pos.mpr hnorm_pos
    have hmul_le : ‖lam‖ * ‖z - z₀‖ * (1 / Real.sqrt ‖lam‖) ≤ A := by
      have h1 : ‖lam‖ * ‖z - z₀‖ * ‖z₀‖ ≤ ‖lam‖ * ‖z - z₀‖ * ‖z + z₀‖ :=
        mul_le_mul_of_nonneg_left hclose (by positivity)
      rw [← hz0_val]
      exact h1.trans hres
    have hsq : Real.sqrt ‖lam‖ * Real.sqrt ‖lam‖ = ‖lam‖ :=
      Real.mul_self_sqrt (le_of_lt hnorm_pos)
    have hfinal : Real.sqrt ‖lam‖ * ‖z - z₀‖ ≤ A := by
      have hrew : Real.sqrt ‖lam‖ * ‖z - z₀‖ =
          ‖lam‖ * ‖z - z₀‖ * (1 / Real.sqrt ‖lam‖) := by
        rw [← hsq]
        field_simp [hrt_pos.ne']
        ring
      rw [hrew]
      exact hmul_le
    exact (le_div_iff₀ hrt_pos).mpr (by linarith)

/-- Algebraic hyperbolic cosine `(exp x + exp (-x)) / 2`. -/
noncomputable def coshAlg (x : ℝ) : ℝ :=
  (Real.exp x + Real.exp (-x)) / 2

lemma one_le_coshAlg (x : ℝ) : 1 ≤ coshAlg x := by
  unfold coshAlg
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have hinv : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  rw [hinv]
  have hsq : 0 ≤ (Real.exp x - 1) ^ 2 := sq_nonneg _
  have hmul : (Real.exp x + (Real.exp x)⁻¹) * Real.exp x ≥ 2 * Real.exp x := by
    calc
      (Real.exp x + (Real.exp x)⁻¹) * Real.exp x = Real.exp x ^ 2 + 1 := by
        field_simp [hpos.ne']
      _ ≥ 2 * Real.exp x := by linarith
  linarith [(mul_le_mul_iff_left₀ hpos).mp hmul]

lemma coshAlg_sub_one_le_sq {x : ℝ} (hx : |x| ≤ 1) :
    |coshAlg x - 1| ≤ x ^ 2 := by
  unfold coshAlg
  have h1 := Real.abs_exp_sub_one_sub_id_le hx
  have h2 := Real.abs_exp_sub_one_sub_id_le (by rwa [abs_neg] : |-x| ≤ 1)
  have heq : (Real.exp x + Real.exp (-x)) / 2 - 1 =
      ((Real.exp x - 1 - x) + (Real.exp (-x) - 1 - (-x))) / 2 := by ring
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri : |(Real.exp x - 1 - x) + (Real.exp (-x) - 1 - (-x))| ≤
      |Real.exp x - 1 - x| + |Real.exp (-x) - 1 - (-x)| := abs_add_le _ _
  linarith

/-- **Claim I12 (Equation 58, Physical Double-Root Non-Lipschitz Obstruction)**:
Along the realizable 3-vertex H6 family `h(x) = 1 / (√2 cosh x)`, `b₀(x) = -i √2 eˣ`,
`L₀₂(x) = x² a₀(x) a₂ᴴ`:
1. All one-port compatibility equations hold identically for every `x ≥ 0`.
2. Data variation satisfies `‖L(x) - L(0)‖_F ≤ 20 * x²` for `0 ≤ x ≤ 1`.
3. Yet the solution distance satisfies `min_± ‖T(x) ∓ T(0)‖_F ≥ √2 * x`.
4. Hence no locally Lipschitz (or differentiable) exact inverse map exists at `L(0)`. -/
theorem i12_double_root_holder_obstruction :
    let hFn : ℝ → ℝ := fun x => 1 / (Real.sqrt 2 * coshAlg x)
    let b0Fn : ℝ → ℂ := fun x => -Complex.I * (Real.sqrt 2 : ℂ) * (Real.exp x : ℂ)
    let c0Fn : ℝ → ℂ := fun x => Complex.I * (Real.sqrt 2 : ℂ) * (Real.exp (-x) : ℂ)
    let T0Fn : ℝ → Traceless2C := fun x => ⟨Complex.I, b0Fn x, c0Fn x⟩
    let L01Fn : ℝ → Fin 2 → Fin 2 → ℂ := fun x => mat2C 1 (hFn x : ℂ) (hFn x : ℂ) 1
    let a0Fn : ℝ → Fin 2 → ℂ := fun x i =>
      if i = 0 then 1 else (1 - Complex.I) / b0Fn x
    let a2 : Fin 2 → ℂ := fun i => if i = 0 then 1 else 1 - Complex.I
    let L02Fn : ℝ → Fin 2 → Fin 2 → ℂ := fun x i j =>
      ((x ^ 2 : ℝ) : ℂ) * outer2C (a0Fn x) a2 i j
    let T2 : Traceless2C := ⟨Complex.I, 1, 2⟩
    (∀ x : ℝ, (T0Fn x).q = 1 ∧ T2.q = 1 ∧ det2C (L01Fn x) ≠ 0 ∧
      (hFn x : ℂ) * (b0Fn x - 2 / b0Fn x) = -2 * Complex.I ∧
      (∃ T1 : Traceless2C, T1.p = Complex.I ∧ T1.q = 1 ∧
        cMatMul (T0Fn x).toMat (L01Fn x) = cMatMul (L01Fn x) (adjoint2C T1.toMat)) ∧
      cMatMul (T0Fn x).toMat (L02Fn x) = cMatMul (L02Fn x) (adjoint2C T2.toMat)) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      frobSq2C (fun i j => L01Fn x i j - L01Fn 0 i j) ≤ 2 * x ^ 4 ∧
      frobSq2C (fun i j => L02Fn x i j - L02Fn 0 i j) ≤ 32 * x ^ 4 ∧
      Complex.normSq (b0Fn x - b0Fn 0) ≥ 2 * x ^ 2) ∧
    (¬ ∃ (Lc η : ℝ), 0 < Lc ∧ 0 < η ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        frobSq2C (fun i j => L01Fn x i j - L01Fn 0 i j) +
          frobSq2C (fun i j => L02Fn x i j - L02Fn 0 i j) ≤ η ^ 2 →
        Complex.normSq (b0Fn x - b0Fn 0) ≤
          Lc ^ 2 * (frobSq2C (fun i j => L01Fn x i j - L01Fn 0 i j) +
            frobSq2C (fun i j => L02Fn x i j - L02Fn 0 i j))) := by
  intro hFn b0Fn c0Fn T0Fn L01Fn a0Fn a2 L02Fn T2
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hb0_ne : ∀ x : ℝ, b0Fn x ≠ 0 := by
    intro x
    unfold b0Fn
    refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hsqrt2_pos.ne'))
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne')
  have hc0_eq : ∀ x : ℝ, c0Fn x = 2 / b0Fn x := by
    intro x
    rw [eq_div_iff (hb0_ne x)]
    unfold b0Fn c0Fn
    have hexp : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 : ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) = 2 := by
      rw [← Complex.ofReal_mul, hsqrt2_sq]; norm_num
    have hrew : Complex.I * (Real.sqrt 2 : ℂ) * (Real.exp (-x) : ℂ) *
        (-Complex.I * (Real.sqrt 2 : ℂ) * (Real.exp x : ℂ)) =
        -(Complex.I ^ 2) * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) *
          ((Real.exp x * Real.exp (-x) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hrew, Complex.I_sq, h2, hexp]
    simp only [Complex.ofReal_one]
    norm_num
  have h58 : ∀ x : ℝ, (hFn x : ℂ) * (b0Fn x - 2 / b0Fn x) = -2 * Complex.I := by
    intro x
    rw [← hc0_eq x]
    have hcosh_pos : 0 < coshAlg x := lt_of_lt_of_le zero_lt_one (one_le_coshAlg x)
    have hden_ne1 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt2_pos.ne'
    have hden_ne2 : (coshAlg x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcosh_pos.ne'
    unfold hFn b0Fn c0Fn coshAlg
    push_cast
    field_simp [hden_ne1, hden_ne2]
    ring
  have hdet_pos : ∀ x : ℝ, 0 < 1 - (hFn x) ^ 2 := by
    intro x
    have hc1 := one_le_coshAlg x
    have hle : hFn x ≤ 1 / Real.sqrt 2 := by
      unfold hFn
      rw [div_le_iff₀ (mul_pos hsqrt2_pos (by linarith))]
      have hmul : 1 / Real.sqrt 2 * (Real.sqrt 2 * coshAlg x) = coshAlg x := by
        field_simp [hsqrt2_pos.ne']
      linarith [hmul]
    have hnn : 0 ≤ hFn x := by
      unfold hFn
      exact div_nonneg zero_le_one (mul_nonneg hsqrt2_pos.le (le_trans zero_le_one hc1))
    have hsq : (hFn x) ^ 2 ≤ 1 / 2 := by
      have h1 : (hFn x) ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by nlinarith
      have h2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
        rw [div_pow, one_pow, sq, hsqrt2_sq]
      linarith
    linarith
  have hshared : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      frobSq2C (fun i j => L01Fn x i j - L01Fn 0 i j) ≤ 2 * x ^ 4 ∧
      frobSq2C (fun i j => L02Fn x i j - L02Fn 0 i j) ≤ 32 * x ^ 4 ∧
      2 * x ^ 2 ≤ Complex.normSq (b0Fn x - b0Fn 0) := by
    intro x hx0 hx1
    have hcosh0 : coshAlg 0 = 1 := by
      unfold coshAlg
      simp only [neg_zero, Real.exp_zero]
      norm_num
    have hcosh_pos : 0 < coshAlg x := lt_of_lt_of_le zero_lt_one (one_le_coshAlg x)
    have hL01_diff : frobSq2C (fun i j => L01Fn x i j - L01Fn 0 i j) =
        2 * (hFn x - hFn 0) ^ 2 := by
      unfold frobSq2C L01Fn mat2C
      simp only [sub_self, Complex.normSq_zero, zero_add, add_zero]
      rw [← Complex.ofReal_sub, Complex.normSq_ofReal]
      ring
    have hh_diff : |hFn x - hFn 0| ≤ x ^ 2 / Real.sqrt 2 := by
      unfold hFn
      rw [hcosh0, mul_one]
      have hxabs : |x| ≤ 1 := by rw [abs_of_nonneg hx0]; exact hx1
      have hc_sub : |coshAlg x - 1| ≤ x ^ 2 := coshAlg_sub_one_le_sq hxabs
      have hrew : 1 / (Real.sqrt 2 * coshAlg x) - 1 / Real.sqrt 2 =
          -(coshAlg x - 1) / (Real.sqrt 2 * coshAlg x) := by
        field_simp [hsqrt2_pos.ne', hcosh_pos.ne']
        ring
      rw [hrew, abs_div, abs_neg, abs_of_pos (mul_pos hsqrt2_pos hcosh_pos)]
      have h1 : |coshAlg x - 1| / (Real.sqrt 2 * coshAlg x) ≤
          x ^ 2 / (Real.sqrt 2 * coshAlg x) :=
        div_le_div_of_nonneg_right hc_sub (le_of_lt (mul_pos hsqrt2_pos hcosh_pos))
      have h2 : x ^ 2 / (Real.sqrt 2 * coshAlg x) ≤ x ^ 2 / Real.sqrt 2 := by
        rw [le_div_iff₀ hsqrt2_pos]
        have hmul : x ^ 2 / (Real.sqrt 2 * coshAlg x) * Real.sqrt 2 = x ^ 2 / coshAlg x := by
          field_simp [hsqrt2_pos.ne', hcosh_pos.ne']
        rw [hmul, div_le_iff₀ hcosh_pos]
        have hc_ge1 := one_le_coshAlg x
        nlinarith [sq_nonneg x]
      exact h1.trans h2
    have h1_bound : frobSq2C (fun i j => L01Fn x i j - L01Fn 0 i j) ≤ 2 * x ^ 4 := by
      rw [hL01_diff]
      have hsq : (hFn x - hFn 0) ^ 2 ≤ (x ^ 2 / Real.sqrt 2) ^ 2 := by
        rw [← sq_abs (hFn x - hFn 0)]
        exact pow_le_pow_left₀ (abs_nonneg _) hh_diff 2
      have hdiv2 : (x ^ 2 / Real.sqrt 2) ^ 2 = x ^ 4 / 2 := by
        rw [div_pow, Real.sq_sqrt zero_le_two]
        ring
      linarith [hsq, hdiv2, pow_nonneg hx0 4]
    have h2_bound : frobSq2C (fun i j => L02Fn x i j - L02Fn 0 i j) ≤ 32 * x ^ 4 := by
      have h0_zero : L02Fn 0 = fun _ _ => 0 := by
        funext i j
        unfold L02Fn
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.ofReal_zero,
          zero_mul]
      rw [h0_zero]
      have hsub_zero : (fun i j => L02Fn x i j - 0) = L02Fn x := by funext i j; ring
      rw [hsub_zero]
      have ha0_1v : a0Fn x 1 = (1 - Complex.I) / b0Fn x := by simp [a0Fn]
      have ha0_0v : a0Fn x 0 = 1 := by simp [a0Fn]
      have ha2_0v : a2 0 = 1 := by simp [a2]
      have ha2_1v : a2 1 = 1 - Complex.I := by simp [a2]
      have ha0_norm : Complex.normSq (a0Fn x 1) ≤ 1 := by
        rw [ha0_1v]
        unfold b0Fn
        rw [Complex.normSq_div, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_neg,
          Complex.normSq_I, one_mul, Complex.normSq_ofReal, Complex.normSq_ofReal]
        have h1mi : Complex.normSq (1 - Complex.I) = 2 := by
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
            Complex.one_im, Complex.I_re, Complex.I_im]
          norm_num
        rw [h1mi, hsqrt2_sq]
        have hexp_ge1 : 1 ≤ Real.exp x := Real.one_le_exp hx0
        have hden : 2 ≤ 2 * (Real.exp x * Real.exp x) := by nlinarith
        exact div_le_one_of_le₀ hden (by positivity)
      have ha2_sq : Complex.normSq (a2 0) = 1 ∧ Complex.normSq (a2 1) = 2 := by
        rw [ha2_0v, ha2_1v, Complex.normSq_one]
        refine ⟨rfl, ?_⟩
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
          Complex.one_im, Complex.I_re, Complex.I_im]
        norm_num
      have ha0_0 : Complex.normSq (a0Fn x 0) = 1 := by
        rw [ha0_0v, Complex.normSq_one]
      have hout_norm : frobSq2C (outer2C (a0Fn x) a2) ≤ 6 := by
        unfold frobSq2C outer2C
        simp only [Complex.normSq_mul, Complex.normSq_conj, ha0_0, ha2_sq.1, ha2_sq.2]
        nlinarith
      have hL02_norm : frobSq2C (L02Fn x) = x ^ 4 * frobSq2C (outer2C (a0Fn x) a2) := by
        unfold frobSq2C L02Fn
        simp only [Complex.normSq_mul, Complex.normSq_ofReal]
        ring
      rw [hL02_norm]
      nlinarith [pow_nonneg hx0 4]
    have h3_bound : 2 * x ^ 2 ≤ Complex.normSq (b0Fn x - b0Fn 0) := by
      unfold b0Fn
      rw [Real.exp_zero]
      have hrew : -Complex.I * (Real.sqrt 2 : ℂ) * (Real.exp x : ℂ) -
          -Complex.I * (Real.sqrt 2 : ℂ) * ((1 : ℝ) : ℂ) =
          -Complex.I * (((Real.sqrt 2 * (Real.exp x - 1) : ℝ)) : ℂ) := by
        push_cast; ring
      rw [hrew, Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_I, one_mul,
        Complex.normSq_ofReal]
      have hexp_ge : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
      have h1 : Real.sqrt 2 * x ≤ Real.sqrt 2 * (Real.exp x - 1) :=
        mul_le_mul_of_nonneg_left hexp_ge (le_of_lt hsqrt2_pos)
      have h2 : (Real.sqrt 2 * x) ^ 2 ≤ (Real.sqrt 2 * (Real.exp x - 1)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (le_of_lt hsqrt2_pos) hx0) h1 2
      have h3 : 2 * x ^ 2 = (Real.sqrt 2 * x) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two]
      rw [← sq]
      linarith [h2, h3]
    exact ⟨h1_bound, h2_bound, h3_bound⟩
  refine ⟨?_, hshared, ?_⟩
  { intro x
    refine ⟨?_, ?_, ?_, h58 x, ?_, ?_⟩
    · unfold T0Fn Traceless2C.q
      rw [hc0_eq x]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      field_simp [hb0_ne x]
      linear_combination hI2
    · unfold T2 Traceless2C.q
      rw [Complex.I_sq]; ring
    · unfold det2C L01Fn mat2C
      have hd : (1 : ℂ) * 1 - (hFn x : ℂ) * (hFn x : ℂ) = ((1 - hFn x ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hd]
      exact Complex.ofReal_ne_zero.mpr (hdet_pos x).ne'
    · -- T1 = (L01⁻¹ T0 L01)ᴴ
      let d := (1 - hFn x ^ 2 : ℝ)
      let T0 := T0Fn x
      let L := L01Fn x
      let M := cMatMul (adjugate2C L) (cMatMul T0.toMat L)
      have htr : M 0 0 + M 1 1 = 0 := by
        unfold M cMatMul adjugate2C T0 T0Fn Traceless2C.toMat L L01Fn mat2C
        simp only [Fin.sum_univ_two, Fin.isValue]; ring
      have hM00_eq : M 0 0 = -Complex.I * ((d : ℝ) : ℂ) := by
        have h58x := h58 x
        rw [← hc0_eq x] at h58x
        dsimp only [M, T0, T0Fn, L, L01Fn, d]
        unfold cMatMul adjugate2C Traceless2C.toMat mat2C
        simp only [Fin.sum_univ_two, Fin.isValue]
        push_cast
        calc
          1 * (Complex.I * 1 + b0Fn x * (hFn x : ℂ)) +
              -(hFn x : ℂ) * (c0Fn x * 1 + -Complex.I * (hFn x : ℂ))
              = Complex.I * (1 + (hFn x : ℂ) ^ 2) + (hFn x : ℂ) * (b0Fn x - c0Fn x) := by ring
          _ = Complex.I * (1 + (hFn x : ℂ) ^ 2) + (-2 * Complex.I) := by rw [h58x]
          _ = -Complex.I * (1 - (hFn x : ℂ) ^ 2) := by ring
      have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hdet_pos x).ne'
      let T1 : Traceless2C :=
        ⟨starRingEnd ℂ (M 0 0 / (d : ℂ)), starRingEnd ℂ (M 1 0 / (d : ℂ)),
         starRingEnd ℂ (M 0 1 / (d : ℂ))⟩
      have hp1 : T1.p = Complex.I := by
        unfold T1
        rw [hM00_eq]
        have hdiv : -Complex.I * (d : ℂ) / (d : ℂ) = -Complex.I :=
          mul_div_cancel_right₀ (-Complex.I) hd_ne
        rw [hdiv, map_neg, Complex.conj_I, neg_neg]
      have hq1 : T1.q = 1 := by
        unfold T1 Traceless2C.q
        rw [← map_pow, ← map_mul, ← map_add]
        have hM11 : M 1 1 = -M 0 0 := eq_neg_of_add_eq_zero_right htr
        have hq0 : T0.q = 1 := by
          unfold T0 T0Fn Traceless2C.q; rw [hc0_eq x, Complex.I_sq]; field_simp [hb0_ne x]; ring
        have hdetL : det2C L = (d : ℂ) := by
          unfold det2C L L01Fn mat2C d; push_cast; ring
        have hdetM : det2C M = -(d : ℂ) ^ 2 := by
          unfold M
          rw [det2C_mul, det2C_mul]
          have hdet_adj : det2C (adjugate2C L) = det2C L := by
            unfold det2C adjugate2C mat2C; ring
          rw [hdet_adj, traceless2C_det, hq0, hdetL]
          ring
        have hsq_val : (M 0 0 / (d : ℂ)) ^ 2 + (M 1 0 / (d : ℂ)) * (M 0 1 / (d : ℂ)) = 1 := by
          have hdm : det2C M = M 0 0 * M 1 1 - M 0 1 * M 1 0 := rfl
          rw [hM11] at hdm
          have hnum : M 0 0 ^ 2 + M 1 0 * M 0 1 = (d : ℂ) ^ 2 := by
            linear_combination hdm - hdetM
          field_simp [hd_ne]
          exact hnum
        rw [hsq_val, map_one]
      refine ⟨T1, hp1, hq1, ?_⟩
      have hss : ∀ z : ℂ, starRingEnd ℂ (starRingEnd ℂ z) = z := fun z =>
        Complex.ext (by simp) (by simp)
      have hM11 : M 1 1 = -M 0 0 := eq_neg_of_add_eq_zero_right htr
      have hadj1 : adjoint2C T1.toMat = fun i j => M i j / (d : ℂ) := by
        rw [mat2C_eq_iff]
        unfold adjoint2C T1 Traceless2C.toMat mat2C
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [hss]
        · simp only [hss]
        · simp only [hss]
        · simp only [map_neg, hss]; change -(M 0 0 / (d : ℂ)) = M 1 1 / (d : ℂ); rw [hM11]; ring
      rw [hadj1]
      have hmul : cMatMul L (fun i j => M i j / (d : ℂ)) =
          fun i j => cMatMul L M i j / (d : ℂ) := by
        funext i j; unfold cMatMul; simp only [Fin.sum_univ_two, Fin.isValue]; ring
      rw [hmul]
      have hLM : cMatMul L M = fun i j => (d : ℂ) * cMatMul T0.toMat L i j := by
        unfold M
        rw [← cMatMul_assoc, cMatMul_adjugate2C_right]
        have hdetL : det2C L = (d : ℂ) := by unfold det2C L L01Fn mat2C d; push_cast; ring
        rw [hdetL]
        funext i j
        unfold cMatMul id2C mat2C
        rcases fin2_eq_zero_or_one i with rfl | rfl <;>
          (simp only [Fin.sum_univ_two, Fin.isValue]; ring)
      rw [hLM]
      funext i j
      field_simp [hd_ne] <;> ring
    · -- T0(x) L02(x) = L02(x) T2ᴴ
      have heig0 : mulVec2C (T0Fn x).toMat (a0Fn x) = a0Fn x := by
        rw [vec2C_eq_iff]
        unfold mulVec2C T0Fn Traceless2C.toMat a0Fn mat2C
        have ha0_0 : (if (0 : Fin 2) = 0 then (1 : ℂ) else (1 - Complex.I) / b0Fn x) = 1 :=
          by simp
        have ha0_1 : (if (1 : Fin 2) = 0 then (1 : ℂ) else (1 - Complex.I) / b0Fn x) =
            (1 - Complex.I) / b0Fn x := by simp
        rw [ha0_0, ha0_1, hc0_eq x]
        refine ⟨by field_simp [hb0_ne x]; ring, ?_⟩
        field_simp [hb0_ne x]
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination hI2
      have heig2 : mulVec2C T2.toMat a2 = a2 := by
        rw [vec2C_eq_iff]
        unfold mulVec2C T2 Traceless2C.toMat a2 mat2C
        have ha2_0 : (if (0 : Fin 2) = 0 then (1 : ℂ) else 1 - Complex.I) = 1 := by simp
        have ha2_1 : (if (1 : Fin 2) = 0 then (1 : ℂ) else 1 - Complex.I) =
            1 - Complex.I := by simp
        rw [ha2_0, ha2_1]
        refine ⟨by ring, ?_⟩
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination hI2
      have hout : cMatMul (T0Fn x).toMat (outer2C (a0Fn x) a2) =
          cMatMul (outer2C (a0Fn x) a2) (adjoint2C T2.toMat) := by
        refine (i9_rank_one_line_characterization (T0Fn x) T2 (a0Fn x) a2
          (Or.inl one_ne_zero) (Or.inl one_ne_zero)).1.mpr ⟨1, ?_, ?_⟩
        · simp only [one_mul]; exact heig0
        · simp only [map_one, one_mul]; exact heig2
      rw [mat2C_eq_iff] at hout ⊢
      unfold cMatMul adjoint2C at hout ⊢
      dsimp only [L02Fn]
      simp only [Fin.sum_univ_two, Fin.isValue] at hout ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · linear_combination ((x ^ 2 : ℝ) : ℂ) * hout.1
      · linear_combination ((x ^ 2 : ℝ) : ℂ) * hout.2.1
      · linear_combination ((x ^ 2 : ℝ) : ℂ) * hout.2.2.1
      · linear_combination ((x ^ 2 : ℝ) : ℂ) * hout.2.2.2
  }
  { rintro ⟨Lc, η, hLc, hη, hLip⟩
    -- Choose x > 0 small enough so `x ≤ 1`, `34 * x^4 ≤ η^2`, and `34 * Lc^2 * x^2 < 2`.
    have hex_n : ∃ N : ℕ, 0 < N ∧ (1 : ℝ) / (N : ℝ) ≤ 1 ∧
        34 * ((1 : ℝ) / (N : ℝ)) ^ 4 ≤ η ^ 2 ∧
        34 * Lc ^ 2 * ((1 : ℝ) / (N : ℝ)) ^ 2 < 2 := by
      let B : ℝ := max 1 (max (Real.sqrt 34 / η + 1) (Real.sqrt (17 * Lc ^ 2) + 1))
      obtain ⟨N, hN⟩ := exists_nat_gt B
      have hB_ge1 : 1 ≤ B := le_max_left _ _
      have hN_pos : 0 < N := by
        have h1 : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt hB_ge1 hN
        exact Nat.cast_pos.mp (zero_lt_one.trans h1)
      have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have hx_le1 : (1 : ℝ) / (N : ℝ) ≤ 1 := by
        rw [div_le_one hN_rpos]
        exact le_of_lt (lt_of_le_of_lt hB_ge1 hN)
      have hB_eta : Real.sqrt 34 / η < (N : ℝ) := by
        have hle := le_max_left (Real.sqrt 34 / η + 1) (Real.sqrt (17 * Lc ^ 2) + 1)
        have hle2 := hle.trans (le_max_right 1 _)
        linarith
      have hB_Lc : Real.sqrt (17 * Lc ^ 2) < (N : ℝ) := by
        have hle := le_max_right (Real.sqrt 34 / η + 1) (Real.sqrt (17 * Lc ^ 2) + 1)
        have hle2 := hle.trans (le_max_right 1 _)
        linarith
      have h1 : 34 * ((1 : ℝ) / (N : ℝ)) ^ 4 ≤ η ^ 2 := by
        have hsq : 34 / η ^ 2 ≤ (N : ℝ) ^ 2 := by
          have hpos1 : 0 ≤ Real.sqrt 34 / η := by positivity
          have hle := pow_le_pow_left₀ hpos1 (le_of_lt hB_eta) 2
          rw [div_pow, Real.sq_sqrt (by norm_num)] at hle
          exact hle
        have hpow4 : ((1 : ℝ) / (N : ℝ)) ^ 4 ≤ ((1 : ℝ) / (N : ℝ)) ^ 2 := by
          have h01 : 0 ≤ (1 : ℝ) / (N : ℝ) := by positivity
          have hsq_le1 : ((1 : ℝ) / (N : ℝ)) ^ 2 ≤ 1 := by nlinarith
          calc
            ((1 : ℝ) / (N : ℝ)) ^ 4 = ((1 : ℝ) / (N : ℝ)) ^ 2 * ((1 : ℝ) / (N : ℝ)) ^ 2 := by ring
            _ ≤ 1 * ((1 : ℝ) / (N : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_right hsq_le1 (sq_nonneg _)
            _ = ((1 : ℝ) / (N : ℝ)) ^ 2 := one_mul _
        have h34_le : 34 * ((1 : ℝ) / (N : ℝ)) ^ 2 ≤ η ^ 2 := by
          rw [div_pow, one_pow, mul_one_div, div_le_iff₀ (pow_pos hN_rpos 2)]
          have hmul := (div_le_iff₀ (pow_pos hη 2)).mp hsq
          linarith
        nlinarith
      have h2 : 34 * Lc ^ 2 * ((1 : ℝ) / (N : ℝ)) ^ 2 < 2 := by
        have hsq : 17 * Lc ^ 2 < (N : ℝ) ^ 2 := by
          have hpos1 : 0 ≤ Real.sqrt (17 * Lc ^ 2) := Real.sqrt_nonneg _
          have hlt : (Real.sqrt (17 * Lc ^ 2)) ^ 2 < (N : ℝ) ^ 2 := by nlinarith
          rwa [Real.sq_sqrt (by positivity)] at hlt
        rw [div_pow, one_pow, mul_one_div, div_lt_iff₀ (pow_pos hN_rpos 2)]
        linarith
      exact ⟨N, hN_pos, hx_le1, h1, h2⟩
    obtain ⟨N, hN_pos, hx1, hη_bd, hLc_bd⟩ := hex_n
    let x : ℝ := 1 / (N : ℝ)
    have hx_pos : 0 < x := div_pos zero_lt_one (Nat.cast_pos.mpr hN_pos)
    obtain ⟨hL1, hL2, hb_low⟩ := hshared x (le_of_lt hx_pos) hx1
    have hsum_le : frobSq2C (fun i j => L01Fn x i j - L01Fn 0 i j) +
        frobSq2C (fun i j => L02Fn x i j - L02Fn 0 i j) ≤ 34 * x ^ 4 := by linarith
    have hcontra := hLip x (le_of_lt hx_pos) hx1 (hsum_le.trans hη_bd)
    have hup : Lc ^ 2 * (frobSq2C (fun i j => L01Fn x i j - L01Fn 0 i j) +
        frobSq2C (fun i j => L02Fn x i j - L02Fn 0 i j)) ≤ 34 * Lc ^ 2 * x ^ 4 := by
      have := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg Lc)
      linarith
    have hx2_pos : 0 < x ^ 2 := pow_pos hx_pos 2
    have hdiv : 2 * x ^ 2 ≤ 34 * Lc ^ 2 * x ^ 4 := hb_low.trans (hcontra.trans hup)
    have hbad : 2 ≤ 34 * Lc ^ 2 * x ^ 2 := by
      nlinarith
    linarith
  }

end ClaimI12

/-! ## Section 7: Claim I13 — Differentiable Sparse Chart, Contraction & Escaping Solutions -/

section ClaimI13

/-- One-port chart parameterization `(59)`: `T(t, b) = (i t, b; (1+t²)/b, -i t)`. -/
noncomputable def onePortMat (t : ℝ) (b : ℂ) : Traceless2C :=
  ⟨Complex.I * (t : ℂ), b, (1 + (t : ℂ) ^ 2) / b⟩

/-- **Claim I13 (Equation 59, Chart Parameterization Properties)**: For `b ≠ 0`, `onePortMat t b`
identically satisfies `p = i t`, `trace = 0`, and `q = 1`. -/
theorem i13_onePortMat_properties (t : ℝ) (b : ℂ) (hb : b ≠ 0) :
    (onePortMat t b).p = Complex.I * (t : ℂ) ∧
    trace2C (onePortMat t b).toMat = 0 ∧
    (onePortMat t b).q = 1 := by
  refine ⟨rfl, traceless2C_trace _, ?_⟩
  unfold onePortMat Traceless2C.q
  field_simp [hb]
  have hI2 : (Complex.I * (t : ℂ)) ^ 2 = -((t : ℂ) ^ 2) := by
    calc
      (Complex.I * (t : ℂ)) ^ 2 = Complex.I ^ 2 * (t : ℂ) ^ 2 := by ring
      _ = -1 * (t : ℂ) ^ 2 := by rw [Complex.I_sq]
      _ = -((t : ℂ) ^ 2) := by ring
  linear_combination hI2

/-- **Claim I13 (Equation 63, Frozen-Row Tangent & Anticommutation)**: If `T_f² = I`,
`T_f a = λ a` (`λ² = 1`), and `T_f D + D T_f = 0`, then `D a` lies in the opposite `-λ`
eigenspace; for the frozen orthogonal row `ℓ = (-a₂, a₁)`, `ℓ (D a) ≠ 0` whenever `D a` is
not annihilated by `ℓ` (in particular whenever `a₁ ≠ 0, a₂ ≠ 0` and `D a ≠ 0`). -/
theorem i13_frozen_row_tangent_and_rank (T_f D : Traceless2C) (a : Fin 2 → ℂ) (lam : ℂ)
    (_hq : T_f.q = 1) (heig : mulVec2C T_f.toMat a = (fun i => lam * a i))
    (hanti : cMatMul T_f.toMat D.toMat = fun i j => -(cMatMul D.toMat T_f.toMat i j)) :
    mulVec2C T_f.toMat (mulVec2C D.toMat a) = (fun i => (-lam) * mulVec2C D.toMat a i) ∧
    ((-a 1) * mulVec2C D.toMat a 0 + a 0 * mulVec2C D.toMat a 1 = 0 ↔
      a 0 * mulVec2C D.toMat a 1 = a 1 * mulVec2C D.toMat a 0) := by
  constructor
  · have hmulVec_assoc : ∀ A B : Fin 2 → Fin 2 → ℂ, ∀ v : Fin 2 → ℂ,
        mulVec2C (cMatMul A B) v = mulVec2C A (mulVec2C B v) := by
      intro A B v
      rw [vec2C_eq_iff]
      unfold mulVec2C cMatMul
      simp only [Fin.sum_univ_two, Fin.isValue]
      refine ⟨by ring, by ring⟩
    have hmul_neg : ∀ A : Fin 2 → Fin 2 → ℂ, ∀ v : Fin 2 → ℂ,
        mulVec2C (fun i j => -(A i j)) v = fun i => -(mulVec2C A v i) := by
      intro A v
      rw [vec2C_eq_iff]
      unfold mulVec2C
      refine ⟨by ring, by ring⟩
    have hscale : ∀ A : Fin 2 → Fin 2 → ℂ, ∀ c : ℂ, ∀ v : Fin 2 → ℂ,
        mulVec2C A (fun i => c * v i) = fun i => c * mulVec2C A v i := by
      intro A c v
      rw [vec2C_eq_iff]
      unfold mulVec2C
      refine ⟨by ring, by ring⟩
    have h0 := congrArg (fun M => mulVec2C M a) hanti
    rw [hmulVec_assoc, hmul_neg, hmulVec_assoc, heig, hscale] at h0
    funext i
    have hi := congrFun h0 i
    linear_combination hi
  · constructor <;> intro h <;> linear_combination h

/-- **Claim I13 (Parameter Bounds `H₀, H₁, H₂`)**: On `|t| ≤ U`, `0 < m ≤ ‖b‖ ≤ V`, the
parameterized involution `T(t, b)` satisfies `‖T(t, b)‖_F ≤ H₀ = 2 U + V + (1 + U²) / m` and
the quotient entry `(1+t²)/b` satisfies exact finite-difference Lipschitz bound `H₁`. -/
theorem i13_parameter_derivative_bounds (U m V : ℝ) (hU : 0 ≤ U) (hm : 0 < m) (hV : m ≤ V) :
    let H0 := 2 * U + V + (1 + U ^ 2) / m
    let H1 := 3 + 2 * U / m + (1 + U ^ 2) / m ^ 2
    (∀ (t : ℝ) (b : ℂ), |t| ≤ U → m ≤ ‖b‖ → ‖b‖ ≤ V →
      (onePortMat t b).frobSq ≤ H0 ^ 2) ∧
    (∀ (t₁ t₂ : ℝ) (b₁ b₂ : ℂ), |t₁| ≤ U → |t₂| ≤ U → m ≤ ‖b₁‖ → m ≤ ‖b₂‖ →
      ‖(1 + (t₁ : ℂ) ^ 2) / b₁ - (1 + (t₂ : ℂ) ^ 2) / b₂‖ ≤
        (2 * U / m) * |t₁ - t₂| + ((1 + U ^ 2) / m ^ 2) * ‖b₁ - b₂‖ ∧
      ‖(onePortMat t₁ b₁).p - (onePortMat t₂ b₂).p‖ +
        ‖(onePortMat t₁ b₁).b - (onePortMat t₂ b₂).b‖ +
        ‖(onePortMat t₁ b₁).c - (onePortMat t₂ b₂).c‖ ≤
        H1 * (|t₁ - t₂| + ‖b₁ - b₂‖)) := by
  intro H0 H1
  refine ⟨?_, ?_⟩
  · intro t b ht hbm hbV
    have hnorm_p : ‖(onePortMat t b).p‖ ≤ U := by
      unfold onePortMat
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact ht
    have hnorm_c : ‖(onePortMat t b).c‖ ≤ (1 + U ^ 2) / m := by
      unfold onePortMat
      rw [norm_div]
      have hnum : ‖1 + (t : ℂ) ^ 2‖ ≤ 1 + U ^ 2 := by
        calc
          ‖1 + (t : ℂ) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖(t : ℂ) ^ 2‖ := norm_add_le _ _
          _ = 1 + |t| ^ 2 := by
            rw [norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 1 + U ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg t) ht 2
            linarith
      -- Direct division comparison since m ≤ ‖b‖:
      rw [div_le_iff₀ (lt_of_lt_of_le hm hbm)]
      have hnum_le : ‖1 + (t : ℂ) ^ 2‖ ≤ (1 + U ^ 2) / m * m := by
        have : (1 + U ^ 2) / m * m = 1 + U ^ 2 := by field_simp [hm.ne']
        linarith
      have hdiv_nn : 0 ≤ (1 + U ^ 2) / m := by positivity
      exact hnum_le.trans (mul_le_mul_of_nonneg_left hbm hdiv_nn)
    unfold Traceless2C.frobSq
    rw [← Complex.sq_norm, ← Complex.sq_norm, ← Complex.sq_norm]
    have hp2 : 2 * ‖(onePortMat t b).p‖ ^ 2 ≤ (2 * U) ^ 2 := by
      have : ‖(onePortMat t b).p‖ ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_p 2
      nlinarith
    have hb2 : ‖(onePortMat t b).b‖ ^ 2 ≤ V ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbV 2
    have hc2 : ‖(onePortMat t b).c‖ ^ 2 ≤ ((1 + U ^ 2) / m) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_c 2
    have hsum : (2 * U) ^ 2 + V ^ 2 + ((1 + U ^ 2) / m) ^ 2 ≤ H0 ^ 2 := by
      have hV_nn : 0 ≤ V := hm.le.trans hV
      have h1 : 0 ≤ 2 * U * V := by positivity
      have h2 : 0 ≤ 2 * U * ((1 + U ^ 2) / m) := by positivity
      have h3 : 0 ≤ V * ((1 + U ^ 2) / m) := by positivity
      unfold H0
      nlinarith
    linarith
  · intro t₁ t₂ b₁ b₂ ht₁ ht₂ hb₁ hb₂
    have hb₁_ne : b₁ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hm hb₁)
    have hb₂_ne : b₂ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hm hb₂)
    have hdiff : (1 + (t₁ : ℂ) ^ 2) / b₁ - (1 + (t₂ : ℂ) ^ 2) / b₂ =
        ((t₁ : ℂ) - (t₂ : ℂ)) * ((t₁ : ℂ) + (t₂ : ℂ)) / b₁ +
          (1 + (t₂ : ℂ) ^ 2) * (b₂ - b₁) / (b₁ * b₂) := by
      field_simp [hb₁_ne, hb₂_ne]; ring
    have hbd_c : ‖(1 + (t₁ : ℂ) ^ 2) / b₁ - (1 + (t₂ : ℂ) ^ 2) / b₂‖ ≤
        (2 * U / m) * |t₁ - t₂| + ((1 + U ^ 2) / m ^ 2) * ‖b₁ - b₂‖ := by
      rw [hdiff]
      have htri := norm_add_le
        (((t₁ : ℂ) - (t₂ : ℂ)) * ((t₁ : ℂ) + (t₂ : ℂ)) / b₁)
        ((1 + (t₂ : ℂ) ^ 2) * (b₂ - b₁) / (b₁ * b₂))
      have hterm1 : ‖((t₁ : ℂ) - (t₂ : ℂ)) * ((t₁ : ℂ) + (t₂ : ℂ)) / b₁‖ ≤
          (2 * U / m) * |t₁ - t₂| := by
        rw [norm_div, norm_mul]
        have hsub : ‖(t₁ : ℂ) - (t₂ : ℂ)‖ = |t₁ - t₂| := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have hsum : ‖(t₁ : ℂ) + (t₂ : ℂ)‖ ≤ 2 * U := by
          rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
          have := abs_add_le t₁ t₂
          linarith
        rw [hsub]
        have hnum : |t₁ - t₂| * ‖(t₁ : ℂ) + (t₂ : ℂ)‖ ≤ |t₁ - t₂| * (2 * U) :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
        have hdiv : |t₁ - t₂| * ‖(t₁ : ℂ) + (t₂ : ℂ)‖ / ‖b₁‖ ≤ (2 * U / m) * |t₁ - t₂| := by
          have hb₁_pos : 0 < ‖b₁‖ := lt_of_lt_of_le hm hb₁
          rw [div_le_iff₀ hb₁_pos]
          have h1 : |t₁ - t₂| * ‖(t₁ : ℂ) + (t₂ : ℂ)‖ ≤ (2 * U / m) * |t₁ - t₂| * m := by
            have hmul_eq : (2 * U / m) * |t₁ - t₂| * m = |t₁ - t₂| * (2 * U) := by
              field_simp [hm.ne']
            rw [hmul_eq]
            exact hnum
          exact h1.trans (mul_le_mul_of_nonneg_left hb₁ (by positivity))
        exact hdiv
      have hterm2 : ‖(1 + (t₂ : ℂ) ^ 2) * (b₂ - b₁) / (b₁ * b₂)‖ ≤
          ((1 + U ^ 2) / m ^ 2) * ‖b₁ - b₂‖ := by
        rw [norm_div, norm_mul, norm_mul, norm_sub_rev b₂ b₁]
        have hnum1 : ‖1 + (t₂ : ℂ) ^ 2‖ ≤ 1 + U ^ 2 := by
          calc
            ‖1 + (t₂ : ℂ) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖(t₂ : ℂ) ^ 2‖ := norm_add_le _ _
            _ = 1 + |t₂| ^ 2 := by
              rw [norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ 1 + U ^ 2 := by
              have := pow_le_pow_left₀ (abs_nonneg t₂) ht₂ 2
              linarith
        have hden : m ^ 2 ≤ ‖b₁‖ * ‖b₂‖ := by nlinarith
        have hnum : ‖1 + (t₂ : ℂ) ^ 2‖ * ‖b₁ - b₂‖ ≤ (1 + U ^ 2) * ‖b₁ - b₂‖ :=
          mul_le_mul_of_nonneg_right hnum1 (norm_nonneg _)
        have hb_pos : 0 < ‖b₁‖ * ‖b₂‖ := mul_pos (lt_of_lt_of_le hm hb₁) (lt_of_lt_of_le hm hb₂)
        rw [div_le_iff₀ hb_pos]
        have h1 : ‖1 + (t₂ : ℂ) ^ 2‖ * ‖b₁ - b₂‖ ≤ ((1 + U ^ 2) / m ^ 2) * ‖b₁ - b₂‖ * m ^ 2 := by
          have hmul_eq : ((1 + U ^ 2) / m ^ 2) * ‖b₁ - b₂‖ * m ^ 2 = (1 + U ^ 2) * ‖b₁ - b₂‖ := by
            field_simp [hm.ne']
          rw [hmul_eq]
          exact hnum
        exact h1.trans (mul_le_mul_of_nonneg_left hden (by positivity))
      linarith
    have hbd_p : ‖(onePortMat t₁ b₁).p - (onePortMat t₂ b₂).p‖ = |t₁ - t₂| := by
      unfold onePortMat
      have hsub : Complex.I * (t₁ : ℂ) - Complex.I * (t₂ : ℂ) =
          Complex.I * ((t₁ - t₂ : ℝ) : ℂ) := by push_cast; ring
      rw [hsub, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hbd_b : ‖(onePortMat t₁ b₁).b - (onePortMat t₂ b₂).b‖ = ‖b₁ - b₂‖ := rfl
    have hbd_c : ‖(onePortMat t₁ b₁).c - (onePortMat t₂ b₂).c‖ ≤
        (2 * U / m) * |t₁ - t₂| + ((1 + U ^ 2) / m ^ 2) * ‖b₁ - b₂‖ := hbd_c
    refine ⟨hbd_c, ?_⟩
    rw [hbd_p, hbd_b]
    have h2Um : 1 + 2 * U / m ≤ H1 := by
      unfold H1
      have hnn : 0 ≤ (1 + U ^ 2) / m ^ 2 := by positivity
      linarith
    have h1Um : 1 + (1 + U ^ 2) / m ^ 2 ≤ H1 := by
      unfold H1
      have hnn : 0 ≤ 2 * U / m := by positivity
      linarith
    have ha : (1 + 2 * U / m) * |t₁ - t₂| ≤ H1 * |t₁ - t₂| :=
      mul_le_mul_of_nonneg_right h2Um (abs_nonneg _)
    have hb : (1 + (1 + U ^ 2) / m ^ 2) * ‖b₁ - b₂‖ ≤ H1 * ‖b₁ - b₂‖ :=
      mul_le_mul_of_nonneg_right h1Um (norm_nonneg _)
    linarith

lemma abs_coord_le_vecNorm {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    |v i| ≤ vecNorm v := by
  have hsq : (v i) ^ 2 ≤ vecSqNorm v :=
    Finset.single_le_sum (f := fun j => (v j) ^ 2) (fun j _ => sq_nonneg (v j))
      (Finset.mem_univ i)
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs] at hrt

/-- **Claim I13 (Equations 61, 62, 64 — Finite-Dimensional Contraction & Quadratic Newton)**:
On `ℝ^d` (`Fin d → ℝ`), any frozen-Jacobian operator `Φ(x) = x - J₀⁻¹ Ψ(x)` satisfying
`‖Φ(x₀) - x₀‖ ≤ r₀ / 8` and `1/2`-contraction on the closed ball `B̄(x₀, r₀)` admits a unique
fixed point `x_* ∈ B̄(x₀, r₀ / 4)` with:
1. Bias bound `‖x_* - x₀‖ ≤ 2 ‖Φ(x₀) - x₀‖ ≤ r₀ / 4`;
2. Geometric convergence of frozen iteration `‖x^{(k)} - x_*‖ ≤ 2⁻ᵏ ‖x^{(0)} - x_*‖`;
3. Quadratic convergence `e_{j+1} ≤ (D / σ) e_j²` for any Newton step with inverse Jacobian
   gain `≤ 2 / σ` and Taylor remainder `≤ (D / 2) e_j²`. -/
theorem i13_frozen_contraction_and_newton {d : ℕ} (Φ : (Fin d → ℝ) → (Fin d → ℝ))
    (x₀ : Fin d → ℝ) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hstep0 : vecNorm (fun i => Φ x₀ i - x₀ i) ≤ r₀ / 8)
    (hcontr : ∀ x y : Fin d → ℝ,
      vecNorm (fun i => x i - x₀ i) ≤ r₀ →
      vecNorm (fun i => y i - x₀ i) ≤ r₀ →
      vecNorm (fun i => Φ x i - Φ y i) ≤ (1 / 2 : ℝ) * vecNorm (fun i => x i - y i)) :
    (∃ x_star : Fin d → ℝ,
      Φ x_star = x_star ∧
      vecNorm (fun i => x_star i - x₀ i) ≤ 2 * vecNorm (fun i => Φ x₀ i - x₀ i) ∧
      vecNorm (fun i => x_star i - x₀ i) ≤ r₀ / 4 ∧
      (∀ x_alt : Fin d → ℝ, Φ x_alt = x_alt →
        vecNorm (fun i => x_alt i - x₀ i) ≤ r₀ → x_alt = x_star) ∧
      (∀ x_init : Fin d → ℝ, vecNorm (fun i => x_init i - x₀ i) ≤ r₀ / 2 →
        let seq : ℕ → Fin d → ℝ := Nat.rec x_init (fun _ prev => Φ prev)
        (∀ k : ℕ, vecNorm (fun i => seq k i - x₀ i) ≤ r₀) ∧
        (∀ k : ℕ, vecNorm (fun i => seq k i - x_star i) ≤
          (1 / 2 : ℝ) ^ k * vecNorm (fun i => x_init i - x_star i)))) ∧
    (∀ (D σ : ℝ) (e_curr e_next : ℝ), 0 < σ → 0 ≤ D → 0 ≤ e_curr →
      e_next ≤ (2 / σ) * ((D / 2) * e_curr ^ 2) →
      e_next ≤ (D / σ) * e_curr ^ 2) := by
  refine ⟨?_, ?_⟩
  · let xseq : ℕ → Fin d → ℝ := Nat.rec x₀ (fun _ prev => Φ prev)
    let δ₀ : ℝ := vecNorm (fun i => Φ x₀ i - x₀ i)
    have hδ₀_nn : 0 ≤ δ₀ := vecNorm_nonneg _
    have hgeom : ∀ k : ℕ,
        vecNorm (fun i => xseq k i - x₀ i) ≤ (2 - 2 * (1 / 2 : ℝ) ^ k) * δ₀ ∧
        vecNorm (fun i => xseq (k + 1) i - xseq k i) ≤ (1 / 2 : ℝ) ^ k * δ₀ := by
      intro k
      induction k with
      | zero =>
        refine ⟨?_, ?_⟩
        · have hx0 : ∀ i, xseq 0 i = x₀ i := fun _ => rfl
          have hzero : vecNorm (fun i => xseq 0 i - x₀ i) = 0 := by
            unfold vecNorm vecSqNorm
            simp only [hx0, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              Finset.sum_const_zero, Real.sqrt_zero]
          have hz : (2 - 2 * (1 : ℝ)) * δ₀ = 0 := by ring
          rw [hzero, pow_zero, hz]
        · have hrew : (fun i => xseq (0 + 1) i - xseq 0 i) = (fun i => Φ x₀ i - x₀ i) :=
            funext fun _ => rfl
          rw [hrew, pow_zero, one_mul]
          exact le_refl δ₀
      | succ k ih =>
        have hball_k : vecNorm (fun i => xseq k i - x₀ i) ≤ r₀ := by
          have h2 : (2 - 2 * (1 / 2 : ℝ) ^ k) * δ₀ ≤ 2 * δ₀ := by
            have hpow : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
            nlinarith
          linarith [ih.1, hstep0]
        have hball_k1 : vecNorm (fun i => xseq (k + 1) i - x₀ i) ≤ r₀ := by
          have htri := vecNorm_add_le (fun i => xseq (k + 1) i - xseq k i)
            (fun i => xseq k i - x₀ i)
          have hrew : (fun i => (xseq (k + 1) i - xseq k i) + (xseq k i - x₀ i)) =
              (fun i => xseq (k + 1) i - x₀ i) := by funext i; ring
          rw [hrew] at htri
          have hstep : (1 / 2 : ℝ) ^ k * δ₀ + (2 - 2 * (1 / 2 : ℝ) ^ k) * δ₀ =
              (2 - 2 * (1 / 2 : ℝ) ^ (k + 1)) * δ₀ := by
            rw [pow_succ]; ring
          have h2 : (2 - 2 * (1 / 2 : ℝ) ^ (k + 1)) * δ₀ ≤ 2 * δ₀ := by
            have hpow : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
            nlinarith
          linarith [ih.1, ih.2, hstep0]
        refine ⟨?_, ?_⟩
        · have htri := vecNorm_add_le (fun i => xseq (k + 1) i - xseq k i)
            (fun i => xseq k i - x₀ i)
          have hrew : (fun i => (xseq (k + 1) i - xseq k i) + (xseq k i - x₀ i)) =
              (fun i => xseq (k + 1) i - x₀ i) := by funext i; ring
          rw [hrew] at htri
          have hstep : (1 / 2 : ℝ) ^ k * δ₀ + (2 - 2 * (1 / 2 : ℝ) ^ k) * δ₀ =
              (2 - 2 * (1 / 2 : ℝ) ^ (k + 1)) * δ₀ := by
            rw [pow_succ]; ring
          linarith [ih.1, ih.2]
        · have hstep_eq : xseq (k + 2) = Φ (xseq (k + 1)) := rfl
          have hstep_eq' : xseq (k + 1) = Φ (xseq k) := rfl
          rw [hstep_eq, hstep_eq']
          have hc := hcontr (xseq (k + 1)) (xseq k) hball_k1 hball_k
          have hpow : (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * δ₀) = (1 / 2 : ℝ) ^ (k + 1) * δ₀ := by
            rw [pow_succ]; ring
          linarith [ih.2]
    have hball_all : ∀ k : ℕ, vecNorm (fun i => xseq k i - x₀ i) ≤ 2 * δ₀ := by
      intro k
      have hpow : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
      nlinarith [(hgeom k).1, hpow, hδ₀_nn]
    have hdiff_tail : ∀ m p : ℕ,
        vecNorm (fun i => xseq (m + p) i - xseq m i) ≤ 2 * (1 / 2 : ℝ) ^ m * δ₀ := by
      intro m p
      have hstrong : vecNorm (fun i => xseq (m + p) i - xseq m i) ≤
          (2 - 2 * (1 / 2 : ℝ) ^ p) * ((1 / 2 : ℝ) ^ m * δ₀) := by
        induction p with
        | zero =>
          have hzero : vecNorm (fun i => xseq (m + 0) i - xseq m i) = 0 := by
            unfold vecNorm vecSqNorm
            simp only [add_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, Finset.sum_const_zero, Real.sqrt_zero]
          rw [hzero]
          norm_num
        | succ p ih =>
          have htri := vecNorm_add_le (fun i => xseq (m + p + 1) i - xseq (m + p) i)
            (fun i => xseq (m + p) i - xseq m i)
          have hrew : (fun i => (xseq (m + p + 1) i - xseq (m + p) i) +
              (xseq (m + p) i - xseq m i)) = (fun i => xseq (m + p + 1) i - xseq m i) := by
            funext i; ring
          rw [hrew] at htri
          have hstep := (hgeom (m + p)).2
          rw [pow_add] at hstep
          have hcomb : (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ p * δ₀ +
              (2 - 2 * (1 / 2 : ℝ) ^ p) * ((1 / 2 : ℝ) ^ m * δ₀) =
              (2 - 2 * (1 / 2 : ℝ) ^ (p + 1)) * ((1 / 2 : ℝ) ^ m * δ₀) := by
            rw [pow_succ]; ring
          rw [← add_assoc m p 1]
          linarith
      have hpow_p : 0 ≤ (1 / 2 : ℝ) ^ p := by positivity
      have hm_nn : 0 ≤ (1 / 2 : ℝ) ^ m * δ₀ := by positivity
      nlinarith
    have hcauchy : ∀ i : Fin d, CauchySeq (fun k => xseq k i) := by
      intro i
      rw [cauchySeq_iff_le_tendsto_0]
      refine ⟨fun N => 4 * (1 / 2 : ℝ) ^ N * δ₀, ?_, ?_, ?_⟩
      · intro N; positivity
      · intro n m N hn hm
        rw [Real.dist_eq]
        have htri : |xseq n i - xseq m i| ≤ |xseq n i - xseq N i| + |xseq m i - xseq N i| := by
          have := abs_add_le (xseq n i - xseq N i) (xseq N i - xseq m i)
          rw [abs_sub_comm (xseq N i) (xseq m i)] at this
          simpa only [sub_add_sub_cancel] using this
        let pn := n - N
        let pm := m - N
        have hpn : N + pn = n := Nat.add_sub_of_le hn
        have hpm : N + pm = m := Nat.add_sub_of_le hm
        rw [← hpn, ← hpm] at htri ⊢
        have h1 := (abs_coord_le_vecNorm (fun j => xseq (N + pn) j - xseq N j) i).trans
          (hdiff_tail N pn)
        have h2 := (abs_coord_le_vecNorm (fun j => xseq (N + pm) j - xseq N j) i).trans
          (hdiff_tail N pm)
        linarith
      · have hlim : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have hmul := ((tendsto_const_nhds (x := (4 : ℝ))).mul hlim).mul
          (tendsto_const_nhds (x := δ₀))
        simpa only [mul_zero, zero_mul] using hmul
    have hex_lim : ∀ i : Fin d, ∃ l : ℝ, Tendsto (fun k => xseq k i) atTop (nhds l) :=
      fun i => cauchySeq_tendsto_of_complete (hcauchy i)
    let x_star : Fin d → ℝ := fun i => Classical.choose (hex_lim i)
    have hx_tendsto : ∀ i : Fin d, Tendsto (fun k => xseq k i) atTop (nhds (x_star i)) :=
      fun i => Classical.choose_spec (hex_lim i)
    have htendsto_sq_sum : ∀ (v : Fin d → ℝ),
        Tendsto (fun k => vecSqNorm (fun i => xseq k i - v i)) atTop
          (nhds (vecSqNorm (fun i => x_star i - v i))) := by
      intro v
      unfold vecSqNorm
      have hterm : ∀ i : Fin d,
          Tendsto (fun k => (xseq k i - v i) ^ 2) atTop (nhds ((x_star i - v i) ^ 2)) := by
        intro i
        exact ((hx_tendsto i).sub tendsto_const_nhds).pow 2
      have hfin : ∀ s : Finset (Fin d),
          Tendsto (fun k => ∑ i ∈ s, (xseq k i - v i) ^ 2) atTop
            (nhds (∑ i ∈ s, (x_star i - v i) ^ 2)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
        | @insert a s' ha ih =>
          simp only [Finset.sum_insert ha]
          exact (hterm a).add ih
      exact hfin Finset.univ
    have hstar_ball : vecNorm (fun i => x_star i - x₀ i) ≤ 2 * δ₀ := by
      have hsq_le : vecSqNorm (fun i => x_star i - x₀ i) ≤ (2 * δ₀) ^ 2 := by
        refine le_of_tendsto (htendsto_sq_sum x₀) (Eventually.of_forall fun k => ?_)
        have hk := hball_all k
        have hsq := pow_le_pow_left₀ (vecNorm_nonneg _) hk 2
        unfold vecNorm at hsq
        rwa [Real.sq_sqrt (vecSqNorm_nonneg _)] at hsq
      exact (Real.sqrt_le_iff.mpr ⟨by linarith, hsq_le⟩)
    have hstar_r4 : vecNorm (fun i => x_star i - x₀ i) ≤ r₀ / 4 := by
      linarith [hstar_ball, hstep0]
    have hstar_r : vecNorm (fun i => x_star i - x₀ i) ≤ r₀ := by linarith
    have hstar_tail : ∀ m : ℕ,
        vecNorm (fun i => xseq m i - x_star i) ≤ 2 * (1 / 2 : ℝ) ^ m * δ₀ := by
      intro m
      have hsq_le : vecSqNorm (fun i => xseq m i - x_star i) ≤
          (2 * (1 / 2 : ℝ) ^ m * δ₀) ^ 2 := by
        have hlim : Tendsto (fun N => vecSqNorm (fun i => xseq N i - xseq m i)) atTop
            (nhds (vecSqNorm (fun i => x_star i - xseq m i))) := htendsto_sq_sum (xseq m)
        have hsym : vecSqNorm (fun i => xseq m i - x_star i) =
            vecSqNorm (fun i => x_star i - xseq m i) := by
          unfold vecSqNorm
          refine Finset.sum_congr rfl (fun i _ => by ring)
        rw [hsym]
        refine le_of_tendsto hlim ?_
        rw [eventually_atTop]
        refine ⟨m, fun N hN => ?_⟩
        let p := N - m
        have hp_eq : m + p = N := Nat.add_sub_of_le hN
        rw [← hp_eq]
        have hp := hdiff_tail m p
        have hsq := pow_le_pow_left₀ (vecNorm_nonneg _) hp 2
        unfold vecNorm at hsq
        rwa [Real.sq_sqrt (vecSqNorm_nonneg _)] at hsq
      exact (Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩)
    have hfp : Φ x_star = x_star := by
      have hzero : vecNorm (fun i => Φ x_star i - x_star i) ≤ 0 := by
        have hlim : Tendsto (fun m : ℕ => 3 * (1 / 2 : ℝ) ^ m * δ₀) atTop (nhds 0) := by
          have hpow : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (nhds 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
          have hmul := ((tendsto_const_nhds (x := (3 : ℝ))).mul hpow).mul
            (tendsto_const_nhds (x := δ₀))
          simpa only [mul_zero, zero_mul] using hmul
        refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall fun m => ?_)
        have htri := vecNorm_add_le (fun i => Φ x_star i - xseq (m + 1) i)
          (fun i => xseq (m + 1) i - x_star i)
        have hrew : (fun i => (Φ x_star i - xseq (m + 1) i) + (xseq (m + 1) i - x_star i)) =
            (fun i => Φ x_star i - x_star i) := by funext i; ring
        rw [hrew] at htri
        have hm_ball : vecNorm (fun i => xseq m i - x₀ i) ≤ r₀ :=
          (hball_all m).trans (by linarith [hstep0])
        have hc1 : vecNorm (fun i => Φ x_star i - Φ (xseq m) i) ≤
            (1 / 2 : ℝ) * vecNorm (fun i => x_star i - xseq m i) :=
          hcontr x_star (xseq m) hstar_r hm_ball
        have hsym_m : vecNorm (fun i => x_star i - xseq m i) =
            vecNorm (fun i => xseq m i - x_star i) := by
          unfold vecNorm vecSqNorm
          congr 1
          exact Finset.sum_congr rfl (fun i _ => by ring)
        rw [hsym_m] at hc1
        have h1 := hc1.trans (mul_le_mul_of_nonneg_left (hstar_tail m) (by norm_num))
        have h2 := hstar_tail (m + 1)
        have hm1 : xseq (m + 1) = Φ (xseq m) := rfl
        rw [← hm1] at h1
        have hsum_eq : (1 / 2 : ℝ) * (2 * (1 / 2 : ℝ) ^ m * δ₀) +
            2 * (1 / 2 : ℝ) ^ (m + 1) * δ₀ = 2 * (1 / 2 : ℝ) ^ m * δ₀ := by
          rw [pow_succ]; ring
        have hle3 : 2 * (1 / 2 : ℝ) ^ m * δ₀ ≤ 3 * (1 / 2 : ℝ) ^ m * δ₀ := by
          have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
          nlinarith
        linarith
      funext i
      have hi : |Φ x_star i - x_star i| ≤ 0 := by
        calc
          |Φ x_star i - x_star i| ≤ vecNorm (fun j => Φ x_star j - x_star j) :=
            abs_coord_le_vecNorm (fun j => Φ x_star j - x_star j) i
          _ ≤ 0 := hzero
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hi)
    refine ⟨x_star, hfp, hstar_ball, hstar_r4, ?_, ?_⟩
    · intro x_alt hfp_alt halt_ball
      have hle : vecNorm (fun i => x_alt i - x_star i) ≤
          (1 / 2 : ℝ) * vecNorm (fun i => x_alt i - x_star i) := by
        calc
          vecNorm (fun i => x_alt i - x_star i) =
              vecNorm (fun i => Φ x_alt i - Φ x_star i) := by rw [hfp_alt, hfp]
          _ ≤ (1 / 2 : ℝ) * vecNorm (fun i => x_alt i - x_star i) :=
              hcontr x_alt x_star halt_ball hstar_r
      have hzero : vecNorm (fun i => x_alt i - x_star i) ≤ 0 := by linarith
      funext i
      have hi : |x_alt i - x_star i| ≤ 0 :=
        (abs_coord_le_vecNorm _ i).trans hzero
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hi)
    · intro x_init hinit
      intro seq
      have hball_seq : ∀ k : ℕ, vecNorm (fun i => seq k i - x₀ i) ≤ r₀ ∧
          vecNorm (fun i => seq k i - x_star i) ≤
            (1 / 2 : ℝ) ^ k * vecNorm (fun i => x_init i - x_star i) := by
        intro k
        induction k with
        | zero =>
          have hseq0 : (fun i => seq 0 i - x₀ i) = (fun i => x_init i - x₀ i) := rfl
          have hseq0' : (fun i => seq 0 i - x_star i) = (fun i => x_init i - x_star i) := rfl
          refine ⟨by rw [hseq0]; linarith, ?_⟩
          simpa only [hseq0', pow_zero, one_mul]
            using le_refl (vecNorm (fun i => x_init i - x_star i))
        | succ k ih =>
          have hstep_seq : seq (k + 1) = Φ (seq k) := rfl
          have hk_contr := hcontr (seq k) x_star ih.1 hstar_r
          rw [hfp, ← hstep_seq] at hk_contr
          have hdist_star : vecNorm (fun i => seq (k + 1) i - x_star i) ≤
              (1 / 2 : ℝ) ^ (k + 1) * vecNorm (fun i => x_init i - x_star i) := by
            rw [pow_succ]
            have := mul_le_mul_of_nonneg_left ih.2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
            linarith
          have hinit_star : vecNorm (fun i => x_init i - x_star i) ≤ 3 * r₀ / 4 := by
            have htri := vecNorm_sub_le (fun i => x_init i - x₀ i) (fun i => x_star i - x₀ i)
            have hrew : (fun i => (x_init i - x₀ i) - (x_star i - x₀ i)) =
                (fun i => x_init i - x_star i) := by funext i; ring
            rw [hrew] at htri
            linarith
          have htri2 := vecNorm_add_le (fun i => seq (k + 1) i - x_star i)
            (fun i => x_star i - x₀ i)
          have hrew2 : (fun i => (seq (k + 1) i - x_star i) + (x_star i - x₀ i)) =
              (fun i => seq (k + 1) i - x₀ i) := by funext i; ring
          rw [hrew2] at htri2
          have hpow_le : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := by
            have : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 : ℝ) ^ (k + 1) :=
              pow_le_pow_left₀ (by norm_num) (by norm_num) (k + 1)
            simpa only [one_pow] using this
          have hmul_r : (1 / 2 : ℝ) ^ (k + 1) * vecNorm (fun i => x_init i - x_star i) ≤
              3 * r₀ / 4 := by
            have := mul_le_mul hpow_le hinit_star (vecNorm_nonneg _) (by norm_num)
            linarith
          exact ⟨by linarith, hdist_star⟩
      exact ⟨fun k => (hball_seq k).1, fun k => (hball_seq k).2⟩
  · intro D σ e_curr e_next _ _ _ h
    calc
      e_next ≤ (2 / σ) * ((D / 2) * e_curr ^ 2) := h
      _ = (D / σ) * e_curr ^ 2 := by ring

/-- **Claim I13 (Equation 64a, Escaping Regular Solution)**: The regular center `h = 0` is
the limit of identifiable H6 lists `(L₀₁(h), L₀₂(h))` (`0 < h < 1`), yet the true solution has
`b₀(h) = -i h` and lower off-diagonal `c₀(h) = 2 i / h`, so `‖T₀(h)‖_F ≥ 2 / h → ∞` escapes
every compact neighborhood of the center solution `b₀(0) = -2 i`. -/
theorem i13_escaping_regular_solution_counterexample :
    let L01Fn : ℝ → Fin 2 → Fin 2 → ℂ := fun h =>
      mat2C 1 (((h - h ^ 2 / 2 : ℝ) : ℂ)) 1 1
    let a0Fn : ℝ → Fin 2 → ℂ := fun h i =>
      if i = 0 then -Complex.I * (h : ℂ) else 1 - Complex.I
    let a2 : Fin 2 → ℂ := fun i => if i = 0 then 1 else 1 - Complex.I
    let L02Fn : ℝ → Fin 2 → Fin 2 → ℂ := fun h i j =>
      (h : ℂ) * outer2C (a0Fn h) a2 i j
    let T2 : Traceless2C := ⟨Complex.I, 1, 2⟩
    let T0Fn : ℝ → Traceless2C := fun h =>
      ⟨Complex.I, -Complex.I * (h : ℂ), 2 * Complex.I / (h : ℂ)⟩
    (∀ h : ℝ, 0 < h → h < 1 →
      det2C (L01Fn h) ≠ 0 ∧
      (T0Fn h).q = 1 ∧
      (∃ T1 : Traceless2C, T1.p = Complex.I ∧ T1.q = 1 ∧
        cMatMul (T0Fn h).toMat (L01Fn h) = cMatMul (L01Fn h) (adjoint2C T1.toMat)) ∧
      cMatMul (T0Fn h).toMat (L02Fn h) = cMatMul (L02Fn h) (adjoint2C T2.toMat) ∧
      4 / h ^ 2 ≤ (T0Fn h).frobSq) ∧
    (∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      frobSq2C (fun i j => L01Fn h i j - L01Fn 0 i j) ≤ h ^ 2 ∧
      frobSq2C (fun i j => L02Fn h i j - L02Fn 0 i j) ≤ 18 * h ^ 2) := by
  intro L01Fn a0Fn a2 L02Fn T2 T0Fn
  refine ⟨?_, ?_⟩
  · intro h hh0 hh1
    have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0.ne'
    have hdet : det2C (L01Fn h) ≠ 0 := by
      unfold det2C L01Fn mat2C
      have hsub : (1 : ℂ) * 1 - ((h - h ^ 2 / 2 : ℝ) : ℂ) * 1 =
          (((1 - h + h ^ 2 / 2 : ℝ)) : ℂ) := by push_cast; ring
      rw [hsub]
      apply Complex.ofReal_ne_zero.mpr
      nlinarith
    have hq0 : (T0Fn h).q = 1 := by
      unfold T0Fn Traceless2C.q
      field_simp [hh_ne]
      rw [Complex.I_sq]
      ring
    have heig0 : mulVec2C (T0Fn h).toMat (a0Fn h) = a0Fn h := by
      rw [vec2C_eq_iff]
      unfold mulVec2C T0Fn Traceless2C.toMat a0Fn mat2C
      have ha0_0 : (if (0 : Fin 2) = 0 then -Complex.I * (h : ℂ) else 1 - Complex.I) =
          -Complex.I * (h : ℂ) := by simp
      have ha0_1 : (if (1 : Fin 2) = 0 then -Complex.I * (h : ℂ) else 1 - Complex.I) =
          1 - Complex.I := by simp
      rw [ha0_0, ha0_1]
      refine ⟨?_, ?_⟩
      · calc
          Complex.I * (-Complex.I * (h : ℂ)) + -Complex.I * (h : ℂ) * (1 - Complex.I)
              = -Complex.I ^ 2 * (h : ℂ) - Complex.I * (h : ℂ) +
                  Complex.I ^ 2 * (h : ℂ) := by ring
          _ = -Complex.I * (h : ℂ) := by ring
      · have h_term : (2 * Complex.I / (h : ℂ)) * (-Complex.I * (h : ℂ)) = 2 := by
          field_simp [hh_ne]
          rw [Complex.I_sq]
          ring
        rw [h_term, Complex.I_sq]
        ring
    have heig2 : mulVec2C T2.toMat a2 = a2 := by
      rw [vec2C_eq_iff]
      unfold mulVec2C T2 Traceless2C.toMat a2 mat2C
      have ha2_0 : (if (0 : Fin 2) = 0 then (1 : ℂ) else 1 - Complex.I) = 1 := by simp
      have ha2_1 : (if (1 : Fin 2) = 0 then (1 : ℂ) else 1 - Complex.I) =
          1 - Complex.I := by simp
      rw [ha2_0, ha2_1]
      refine ⟨by ring, ?_⟩
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination hI2
    have hout : cMatMul (T0Fn h).toMat (L02Fn h) = cMatMul (L02Fn h) (adjoint2C T2.toMat) := by
      have ha0_1_ne : a0Fn h 1 ≠ 0 := by
        have ha1v : a0Fn h 1 = 1 - Complex.I := by simp [a0Fn]
        rw [ha1v]
        intro hc
        have hre := congrArg Complex.re hc
        simp only [Complex.sub_re, Complex.one_re, Complex.I_re, Complex.zero_re] at hre
        norm_num at hre
      have h0 := (i9_rank_one_line_characterization (T0Fn h) T2 (a0Fn h) a2
        (Or.inr ha0_1_ne) (Or.inl one_ne_zero)).1.mpr ⟨1, by simp only [one_mul]; exact heig0,
          by simp only [map_one, one_mul]; exact heig2⟩
      rw [mat2C_eq_iff] at h0 ⊢
      unfold cMatMul adjoint2C at h0 ⊢
      dsimp only [L02Fn]
      simp only [Fin.sum_univ_two, Fin.isValue] at h0 ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · linear_combination (h : ℂ) * h0.1
      · linear_combination (h : ℂ) * h0.2.1
      · linear_combination (h : ℂ) * h0.2.2.1
      · linear_combination (h : ℂ) * h0.2.2.2
    -- Construct T1 from L01⁻¹ T0 L01
    let u : ℝ := h - h ^ 2 / 2
    let d : ℝ := 1 - u
    have hd_pos : 0 < d := by unfold d u; nlinarith
    have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
    let L := L01Fn h
    let M := cMatMul (adjugate2C L) (cMatMul (T0Fn h).toMat L)
    have htr : M 0 0 + M 1 1 = 0 := by
      unfold M cMatMul adjugate2C T0Fn Traceless2C.toMat L L01Fn mat2C
      simp only [Fin.sum_univ_two, Fin.isValue]; ring
    have hM00_eq : M 0 0 = -Complex.I * (d : ℂ) := by
      unfold M cMatMul adjugate2C T0Fn Traceless2C.toMat L L01Fn mat2C d u
      simp only [Fin.sum_univ_two, Fin.isValue]
      push_cast
      field_simp [hh_ne]
      ring
    let T1 : Traceless2C :=
      ⟨starRingEnd ℂ (M 0 0 / (d : ℂ)), starRingEnd ℂ (M 1 0 / (d : ℂ)),
       starRingEnd ℂ (M 0 1 / (d : ℂ))⟩
    have hp1 : T1.p = Complex.I := by
      unfold T1
      rw [hM00_eq]
      have hdiv : -Complex.I * (d : ℂ) / (d : ℂ) = -Complex.I :=
        mul_div_cancel_right₀ (-Complex.I) hd_ne
      rw [hdiv, map_neg, Complex.conj_I, neg_neg]
    have hq1 : T1.q = 1 := by
      unfold T1 Traceless2C.q
      rw [← map_pow, ← map_mul, ← map_add]
      have hM11 : M 1 1 = -M 0 0 := eq_neg_of_add_eq_zero_right htr
      have hdetL : det2C L = (d : ℂ) := by
        unfold det2C L L01Fn mat2C d u; push_cast; ring
      have hdetM : det2C M = -(d : ℂ) ^ 2 := by
        unfold M; rw [det2C_mul, det2C_mul]
        have hdet_adj : det2C (adjugate2C L) = det2C L := by
          unfold det2C adjugate2C mat2C; ring
        rw [hdet_adj, traceless2C_det, hq0, hdetL]; ring
      have hsq_val : (M 0 0 / (d : ℂ)) ^ 2 + (M 1 0 / (d : ℂ)) * (M 0 1 / (d : ℂ)) = 1 := by
        have hdm : det2C M = M 0 0 * M 1 1 - M 0 1 * M 1 0 := rfl
        rw [hM11] at hdm
        have hnum : M 0 0 ^ 2 + M 1 0 * M 0 1 = (d : ℂ) ^ 2 := by
          linear_combination hdm - hdetM
        field_simp [hd_ne]; linear_combination hnum
      rw [hsq_val, map_one]
    have hlink : cMatMul (T0Fn h).toMat L = cMatMul L (adjoint2C T1.toMat) := by
      have hss : ∀ z : ℂ, starRingEnd ℂ (starRingEnd ℂ z) = z := fun z =>
        Complex.ext (by simp) (by simp)
      have hM11 : M 1 1 = -M 0 0 := eq_neg_of_add_eq_zero_right htr
      have hadj1 : adjoint2C T1.toMat = fun i j => M i j / (d : ℂ) := by
        rw [mat2C_eq_iff]; unfold adjoint2C T1 Traceless2C.toMat mat2C
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [hss]
        · simp only [hss]
        · simp only [hss]
        · simp only [map_neg, hss]; change -(M 0 0 / (d : ℂ)) = M 1 1 / (d : ℂ); rw [hM11]; ring
      rw [hadj1]
      have hmul : cMatMul L (fun i j => M i j / (d : ℂ)) =
          fun i j => cMatMul L M i j / (d : ℂ) := by
        funext i j; unfold cMatMul; simp only [Fin.sum_univ_two, Fin.isValue]; ring
      rw [hmul]
      have hLM : cMatMul L M = fun i j => (d : ℂ) * cMatMul (T0Fn h).toMat L i j := by
        unfold M; rw [← cMatMul_assoc, cMatMul_adjugate2C_right]
        have hdetL : det2C L = (d : ℂ) := by
          unfold det2C L L01Fn mat2C d u; push_cast; ring
        rw [hdetL]; funext i j; unfold cMatMul id2C mat2C
        rcases fin2_eq_zero_or_one i with rfl | rfl <;>
          (simp only [Fin.sum_univ_two, Fin.isValue]; ring)
      rw [hLM]; funext i j; field_simp [hd_ne]
    have hfrob_low : 4 / h ^ 2 ≤ (T0Fn h).frobSq := by
      unfold T0Fn Traceless2C.frobSq
      have hc_ns : Complex.normSq (2 * Complex.I / (h : ℂ)) = 4 / h ^ 2 := by
        rw [Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofReal]
        simp only [Complex.normSq_ofNat, Complex.normSq_I, mul_one]
        ring
      rw [hc_ns]
      linarith [Complex.normSq_nonneg Complex.I, Complex.normSq_nonneg (-Complex.I * (h : ℂ))]
    exact ⟨hdet, hq0, ⟨T1, hp1, hq1, hlink⟩, hout, hfrob_low⟩
  · intro h hh0 hh1
    have h1 : frobSq2C (fun i j => L01Fn h i j - L01Fn 0 i j) ≤ h ^ 2 := by
      have hL0 : L01Fn 0 = mat2C 1 0 1 1 := by
        unfold L01Fn
        have hz : ((0 - (0 : ℝ) ^ 2 / 2 : ℝ) : ℂ) = 0 := by norm_num
        rw [hz]
      rw [hL0]
      unfold frobSq2C L01Fn mat2C
      simp only [sub_self, sub_zero, Complex.normSq_zero, Complex.normSq_ofReal, zero_add, add_zero]
      have hfact : h ^ 2 - (h - h ^ 2 / 2) ^ 2 = h ^ 2 * h * (1 - h / 4) := by ring
      have hsq : (h - h ^ 2 / 2) * (h - h ^ 2 / 2) = (h - h ^ 2 / 2) ^ 2 := (sq _).symm
      have h14 : 0 ≤ 1 - h / 4 := by linarith
      have hnonneg : 0 ≤ h ^ 2 * h * (1 - h / 4) :=
        mul_nonneg (mul_nonneg (sq_nonneg h) hh0) h14
      linarith
    have h2 : frobSq2C (fun i j => L02Fn h i j - L02Fn 0 i j) ≤ 18 * h ^ 2 := by
      have h0_zero : L02Fn 0 = fun _ _ => 0 := by
        funext i j; unfold L02Fn; simp only [Complex.ofReal_zero, zero_mul]
      rw [h0_zero]
      have hsub_zero : (fun i j => L02Fn h i j - 0) = L02Fn h := by funext i j; ring
      rw [hsub_zero]
      have ha0_0v : a0Fn h 0 = -Complex.I * (h : ℂ) := by simp [a0Fn]
      have ha0_1v : a0Fn h 1 = 1 - Complex.I := by simp [a0Fn]
      have ha2_0v : a2 0 = 1 := by simp [a2]
      have ha2_1v : a2 1 = 1 - Complex.I := by simp [a2]
      have ha0_0 : Complex.normSq (a0Fn h 0) = h ^ 2 := by
        rw [ha0_0v]
        simp only [Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_I, one_mul,
          Complex.normSq_ofReal]
        ring
      have ha0_1 : Complex.normSq (a0Fn h 1) = 2 := by
        rw [ha0_1v]
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
          Complex.one_im, Complex.I_re, Complex.I_im]
        norm_num
      have ha2_0 : Complex.normSq (a2 0) = 1 := by
        rw [ha2_0v, Complex.normSq_one]
      have ha2_1 : Complex.normSq (a2 1) = 2 := by
        rw [ha2_1v]
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
          Complex.one_im, Complex.I_re, Complex.I_im]
        norm_num
      have hout_bd : frobSq2C (outer2C (a0Fn h) a2) ≤ 9 := by
        unfold frobSq2C outer2C
        simp only [Complex.normSq_mul, Complex.normSq_conj, ha0_0, ha0_1, ha2_0, ha2_1]
        nlinarith
      have hrew : frobSq2C (L02Fn h) = h ^ 2 * frobSq2C (outer2C (a0Fn h) a2) := by
        unfold frobSq2C L02Fn
        simp only [Complex.normSq_mul, Complex.normSq_ofReal]
        ring
      rw [hrew]
      nlinarith [sq_nonneg h]
    exact ⟨h1, h2⟩

end ClaimI13

end UMT3.Ch09
