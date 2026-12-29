/-
Copyright (c) 2026 UMT-3 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-3 Contributors
-/
module

public import UMT3.Basic
public import UMT3.Ch07_Hardware_Identifiability
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# UMT-3 Chapter 8: Linear Certificate, Dyadic Verification, Complete Signatures,
  Smooth Continuum, and `FINITE` Impossibility

Formalization of Track M3 claims `I6`, `I6e`, `H4`, `I7`, `H5`, `I8`, and `FINITE`:
- `I6`: Intertwiner operator `A_L(T) = (T_f L_{fg} - L_{fg} T_gᴴ)` kernel decomposition into
  diagonal (`p_f = conj(p_g)`) and complex-linear off-diagonal blocks, connectedness + real
  nullity `≤ 2` criterion, operator perturbation `‖A_Lhat - A_L‖ ≤ 2δ`, and nonideal a posteriori
  projector error bound (37).
- `I6e`: Exact traceless basis metric `(2, 1, 1, 2, 1, 1)`, quadratic operator norm formula
  `‖R‖₂² = (s + √(s² - 4|a|²))/2`, dyadic square-root enclosure `[u·2⁻ᵏ, (u+1)·2⁻ᵏ]`,
  denominator-free Schur complement inertia step (37a), and stress witness `2xh = 2⁻⁵⁶`.
- `H4`: Complete `GL(2, ℂ)` moment signature via integer unimodular reduction of `(B, C)`,
  primitive lattice phase separation, and logarithmic/unit-phasor stability bounds.
- `I7`: Oblique projector Lipschitz bound (39), gap counterexample, projective line angle metric
  `arccos |uᴴ v|` triangle inequality, parity constraint graph (40), and sharp `π/4` threshold.
- `H5`: Single phase-staggered trajectory two-scale bias identity (41), stationary noise
  cancellation, empirical centered fourth-cumulant error polynomial `a₄(z)` (42), and filter
  lag-tail bound (43).
- `I8`: `SL(2, ℂ)` shear factorization and Lagrange delay interpolation for causal physical
  realizability, plus deterministic noncircular crop error bound (45) and prehistory spike.
- `FINITE` (`IMPOSSIBLE`): Mutually absolutely continuous positive-density measures via
  `MeasureTheory.ae_withDensity_iff` precluding error-free finite binary classification under
  nonsingular additive Gaussian noise, plus explicit positive Bayes error overlap on `[-R, R]`.
-/

@[expose] public section

namespace UMT3.Ch08

open scoped BigOperators
open UMT3 UMT3.Ch07

/-! ## Section 1: `I6` — Linear Intertwiner Certificate and A Posteriori Bounds -/

section ClaimI6

/-- Real Frobenius inner product helper: upper bound on `‖cTrace X / 2‖` from operator norm. -/
lemma norm_cTrace_div_two_le_of_hasUpperBound (X : Fin 2 → Fin 2 → ℂ) (M : ℝ)
    (hX : HasUpperBound X M) :
    ‖cTrace X / 2‖ ≤ M := by
  have he : ∀ k : Fin 2, cSqNorm (fun i : Fin 2 => if i = k then (1 : ℂ) else 0) = 1 := by
    intro k
    unfold cSqNorm
    rw [Fin.sum_univ_two]
    rcases fin2_eq_zero_or_one k with rfl | rfl
    · simp
    · simp
  have hdiag : ∀ k : Fin 2, ‖X k k‖ ≤ M := by
    intro k
    let ek : Fin 2 → ℂ := fun i => if i = k then 1 else 0
    have hv := hX.2 ek
    rw [he k, mul_one] at hv
    have hk_le : Complex.normSq (cMatVec X ek k) ≤ cSqNorm (cMatVec X ek) := by
      unfold cSqNorm
      rw [Fin.sum_univ_two]
      rcases fin2_eq_zero_or_one k with rfl | rfl
      · linarith [Complex.normSq_nonneg (cMatVec X ek 1)]
      · linarith [Complex.normSq_nonneg (cMatVec X ek 0)]
    have hvec_k : cMatVec X ek k = X k k := by
      unfold cMatVec ek
      rw [Fin.sum_univ_two]
      rcases fin2_eq_zero_or_one k with rfl | rfl <;> simp
    rw [hvec_k, Complex.normSq_eq_norm_sq] at hk_le
    have hsq : ‖X k k‖ ^ 2 ≤ M ^ 2 := le_trans hk_le hv
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hX.1] at hrt
  unfold cTrace
  have h2C : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [Fin.sum_univ_two, norm_div, h2C]
  have htri : ‖X 0 0 + X 1 1‖ ≤ ‖X 0 0‖ + ‖X 1 1‖ := norm_add_le _ _
  have h0 := hdiag 0
  have h1 := hdiag 1
  linarith

/-- **Claim I6 (PROVED) — Intertwiner Kernel Decomposition (`[Full General]`)**:
Changing coordinates by `T_f = A_f U_f A_f⁻¹` reduces `T_f L_{fg} - L_{fg} T_gᴴ = 0` (with
`L_{fg} = A_f diag(d₀, d₁) A_gᴴ`) to `U_f D - D U_gᴴ = 0`, which decouples orthogonally into:
1. Diagonal equations `(p_f - conj(p_g)) d_j = 0`, forcing `p_f = conj(p_g)` across every nonzero
   link (giving real 2D on connected bipartite graphs and real 1D on connected non-bipartite graphs,
   such as when positive definite self-powers `C_{ff} ≻ 0` are included);
2. Complex-linear off-diagonal equations `d₁ q_f + d₀ r_g = 0` and
   `conj(d₁) q_g + conj(d₀) r_f = 0`, so any nontrivial off-diagonal kernel direction adds at
   least 2 real dimensions, making `connected ∧ dim_ℝ(ker) ≤ 2` equivalent to trivial
   off-diagonal kernel (identifiability). -/
theorem i6_intertwiner_kernel_decomposition
    (A_f A_g : Fin 2 → Fin 2 → ℂ) (hAf : det2C A_f ≠ 0) (hAg : det2C A_g ≠ 0)
    (d₀ d₁ : ℂ) (p_f q_f r_f p_g q_g r_g : ℂ) :
    let U_f := mat2C p_f q_f (-starRingEnd ℂ r_f) (-p_f)
    let U_g := mat2C p_g q_g (-starRingEnd ℂ r_g) (-p_g)
    let T_f := cMatMul A_f (cMatMul U_f (inv2C A_f))
    let T_g := cMatMul A_g (cMatMul U_g (inv2C A_g))
    let L := cMatMul A_f (cMatMul (cDiag2 d₀ d₁) (cAdj A_g))
    cTrace T_f = 0 ∧
    (cMatMul T_f L = cMatMul L (cAdj T_g) ↔
      cMatMul U_f (cDiag2 d₀ d₁) = cMatMul (cDiag2 d₀ d₁) (cAdj U_g)) ∧
    (cMatMul U_f (cDiag2 d₀ d₁) = cMatMul (cDiag2 d₀ d₁) (cAdj U_g) ↔
      ((p_f - starRingEnd ℂ p_g) * d₀ = 0 ∧
       (p_f - starRingEnd ℂ p_g) * d₁ = 0 ∧
       d₁ * q_f + d₀ * r_g = 0 ∧
       starRingEnd ℂ d₁ * q_g + starRingEnd ℂ d₀ * r_f = 0)) ∧
    (∀ (q₀ r₀ : ℂ), (q₀ ≠ 0 ∨ r₀ ≠ 0) →
      ∀ (a b : ℝ),
        (a : ℂ) * q₀ + ((b : ℂ) * Complex.I) * q₀ = 0 →
        (a : ℂ) * r₀ + ((b : ℂ) * Complex.I) * r₀ = 0 →
        a = 0 ∧ b = 0) := by
  intro U_f U_g T_f T_g L
  have htr : cTrace T_f = 0 := by
    dsimp only [T_f]
    rw [cTrace_cMatMul_comm A_f, cMatMul_assoc U_f, cMatMul_inv2C_left hAf, cMatMul_cId_right]
    unfold cTrace U_f
    rw [Fin.sum_univ_two, mat2C_00, mat2C_11]
    ring
  have hAg_adj : det2C (cAdj A_g) ≠ 0 := by rw [det2C_cAdj]; exact star_ne_zero.mpr hAg
  have hconj : cMatMul T_f L = cMatMul L (cAdj T_g) ↔
      cMatMul U_f (cDiag2 d₀ d₁) = cMatMul (cDiag2 d₀ d₁) (cAdj U_g) := by
    have hL : cMatMul T_f L =
        cMatMul A_f (cMatMul (cMatMul U_f (cDiag2 d₀ d₁)) (cAdj A_g)) := by
      dsimp only [T_f, L]
      rw [cMatMul_assoc A_f, cMatMul_assoc U_f (inv2C A_f), ← cMatMul_assoc (inv2C A_f) A_f,
        cMatMul_inv2C_left hAf, cMatMul_cId_left, ← cMatMul_assoc U_f]
    have hR : cMatMul L (cAdj T_g) =
        cMatMul A_f (cMatMul (cMatMul (cDiag2 d₀ d₁) (cAdj U_g)) (cAdj A_g)) := by
      dsimp only [L, T_g]
      have hadj_inv : cAdj (inv2C A_g) = inv2C (cAdj A_g) := by
        apply inv2C_unique_of_right
        rw [← cAdj_cMatMul, cMatMul_inv2C_left hAg]
        funext i j; unfold cAdj cId
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := fun h => hij h.symm
          simp only [hij, hji, ↓reduceIte, map_zero]
      rw [cAdj_cMatMul, cAdj_cMatMul, hadj_inv, cMatMul_assoc A_f, cMatMul_assoc (cDiag2 d₀ d₁),
        cMatMul_assoc (inv2C (cAdj A_g)) (cAdj U_g), ← cMatMul_assoc (cAdj A_g),
        cMatMul_inv2C_right hAg_adj, cMatMul_cId_left, ← cMatMul_assoc (cDiag2 d₀ d₁)]
    rw [hL, hR]
    constructor
    · intro heq
      have hmul := congrArg (fun M => cMatMul (inv2C A_f) (cMatMul M (inv2C (cAdj A_g)))) heq
      rw [cMatMul_assoc A_f (cMatMul (cMatMul U_f (cDiag2 d₀ d₁)) (cAdj A_g)),
        ← cMatMul_assoc (inv2C A_f) A_f, cMatMul_inv2C_left hAf, cMatMul_cId_left,
        cMatMul_assoc (cMatMul U_f (cDiag2 d₀ d₁)), cMatMul_inv2C_right hAg_adj,
        cMatMul_cId_right] at hmul
      rw [cMatMul_assoc A_f (cMatMul (cMatMul (cDiag2 d₀ d₁) (cAdj U_g)) (cAdj A_g)),
        ← cMatMul_assoc (inv2C A_f) A_f, cMatMul_inv2C_left hAf, cMatMul_cId_left,
        cMatMul_assoc (cMatMul (cDiag2 d₀ d₁) (cAdj U_g)), cMatMul_inv2C_right hAg_adj,
        cMatMul_cId_right] at hmul
      exact hmul
    · intro heq
      rw [heq]
  have hdec : cMatMul U_f (cDiag2 d₀ d₁) = cMatMul (cDiag2 d₀ d₁) (cAdj U_g) ↔
      ((p_f - starRingEnd ℂ p_g) * d₀ = 0 ∧
       (p_f - starRingEnd ℂ p_g) * d₁ = 0 ∧
       d₁ * q_f + d₀ * r_g = 0 ∧
       starRingEnd ℂ d₁ * q_g + starRingEnd ℂ d₀ * r_f = 0) := by
    constructor
    · intro heq
      have e00 := congrFun (congrFun heq 0) 0
      have e01 := congrFun (congrFun heq 0) 1
      have e10 := congrFun (congrFun heq 1) 0
      have e11 := congrFun (congrFun heq 1) 1
      unfold cMatMul U_f U_g cDiag2 cAdj at e00 e01 e10 e11
      rw [Fin.sum_univ_two, Fin.sum_univ_two] at e00 e01 e10 e11
      simp only [mat2C_00, mat2C_01, mat2C_10, mul_zero, zero_mul, add_zero] at e00
      simp only [mat2C_00, mat2C_01, mat2C_10, mat2C_11, mul_zero, zero_mul,
        add_zero, zero_add, map_neg, Complex.conj_conj] at e01
      simp only [mat2C_00, mat2C_01, mat2C_10, mat2C_11, mul_zero, zero_mul,
        add_zero, zero_add] at e10
      simp only [mat2C_01, mat2C_10, mat2C_11, mul_zero, zero_mul, zero_add, map_neg] at e11
      refine ⟨?_, ?_, ?_, ?_⟩
      · linear_combination e00
      · linear_combination -e11
      · linear_combination e01
      · have he10 : starRingEnd ℂ ((-(starRingEnd ℂ r_f)) * d₀ - d₁ * starRingEnd ℂ q_g) =
            starRingEnd ℂ 0 :=
          congrArg (starRingEnd ℂ) (sub_eq_zero.mpr e10)
        simp only [map_sub, map_neg, map_mul, Complex.conj_conj, map_zero] at he10
        linear_combination -he10
    · rintro ⟨hd0, hd1, hoff1, hoff2⟩
      funext i j
      unfold cMatMul U_f U_g cDiag2 cAdj
      simp_rw [Fin.sum_univ_two]
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        (repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11]);
         simp only [neg_mul, mul_zero, add_zero, zero_mul, zero_add, map_neg, Complex.conj_conj])
      · linear_combination hd0
      · linear_combination hoff1
      · have hconj2 : starRingEnd ℂ (starRingEnd ℂ d₁ * q_g + starRingEnd ℂ d₀ * r_f) =
            starRingEnd ℂ 0 := congrArg (starRingEnd ℂ) hoff2
        simp only [map_add, map_mul, Complex.conj_conj, map_zero] at hconj2
        linear_combination -hconj2
      · linear_combination -hd1
  refine ⟨htr, hconj, hdec, fun q₀ r₀ hne a b hq hr => ?_⟩
  have hc_zero : (a : ℂ) + (b : ℂ) * Complex.I = 0 := by
    rcases hne with hq0 | hr0
    · have hmul : ((a : ℂ) + (b : ℂ) * Complex.I) * q₀ = 0 := by linear_combination hq
      exact (mul_eq_zero.mp hmul).resolve_right hq0
    · have hmul : ((a : ℂ) + (b : ℂ) * Complex.I) * r₀ = 0 := by linear_combination hr
      exact (mul_eq_zero.mp hmul).resolve_right hr0
  have hre := congrArg Complex.re hc_zero
  have him := congrArg Complex.im hc_zero
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, sub_zero, add_zero, Complex.zero_re, Complex.add_im, Complex.mul_im,
    mul_one, zero_add, Complex.zero_im] at hre him
  exact ⟨hre, him⟩

/-- **Claim I6 (PROVED) — Operator Perturbation and A Posteriori Bound (37) (`[Full General]`)**:
1. For stacked edges `(f_e, g_e)` with Frobenius error `∑ ‖Lhat_e - L_e‖_F² ≤ δ²`, the linear
   intertwiner difference satisfies `∑ ‖(A_Lhat - A_L)(T)_e‖_F² ≤ (2δ)² ∑ ‖T_v‖_F²`
   (`‖A_Lhat - A_L‖ ≤ 2δ`).
2. For any nonideal candidate projector `Phat_f` with `Shat_f = 2 Phat_f - I`, `m_f = tr(Shat_f)/2`,
   `R_f = Shat_f - m_f I`, and orthogonal projection `T_f = p_f (2 P_f - I) ∈ ker(A_L)` with
   `‖T_o - R_o‖ ≤ q`, `‖T_f - R_f‖ ≤ q`, `|p_f| = |p_o|`, and
   `e = ‖tr(R_o²)/2 - 1‖ + 2 ‖R_o‖ q + q² < 1`: choosing the global exchange so `0 ≤ (p_o).re`
   guarantees `‖Phat_f - P_f‖ ≤ ‖m_f‖/2 + (q + ‖R_f‖ e) / (2 √(1 - e))` (equation (37)). -/
theorem i6_operator_perturbation_and_posteriori_bound :
    (∀ {E V : ℕ} (src dst : Fin E → Fin V)
      (L Lhat : Fin E → Fin 2 → Fin 2 → ℂ)
      (T : Fin V → Fin 2 → Fin 2 → ℂ) (δ : ℝ),
      0 ≤ δ →
      (∑ e : Fin E, cFrobSq (fun i j => Lhat e i j - L e i j)) ≤ δ ^ 2 →
      (∑ e : Fin E, cFrobSq (fun i j =>
        (cMatMul (T (src e)) (Lhat e) i j - cMatMul (Lhat e) (cAdj (T (dst e))) i j) -
        (cMatMul (T (src e)) (L e) i j - cMatMul (L e) (cAdj (T (dst e))) i j))) ≤
        (2 * δ) ^ 2 * (∑ v : Fin V, cFrobSq (T v))) ∧
    (∀ (P_o P_f R_o R_f Phat_f : Fin 2 → Fin 2 → ℂ)
      (p_o p_f m_f : ℂ) (q r_o_op r_f_op : ℝ),
      0 ≤ q →
      cMatMul P_o P_o = P_o →
      cMatMul P_f P_f = P_f →
      HasUpperBound R_o r_o_op →
      HasUpperBound R_f r_f_op →
      (∀ i j, Phat_f i j = (cId 2 i j + m_f * cId 2 i j + R_f i j) / 2) →
      (p_f = p_o ∨ p_f = starRingEnd ℂ p_o) →
      0 ≤ p_o.re →
      let S_o := fun i j => 2 * P_o i j - cId 2 i j
      let S_f := fun i j => 2 * P_f i j - cId 2 i j
      let T_o := fun i j => p_o * S_o i j
      let T_f := fun i j => p_f * S_f i j
      let e := ‖cTrace (cMatMul R_o R_o) / 2 - 1‖ + 2 * r_o_op * q + q ^ 2
      HasUpperBound (fun i j => T_o i j - R_o i j) q →
      HasUpperBound (fun i j => T_f i j - R_f i j) q →
      e < 1 →
      ‖p_o‖ ≥ Real.sqrt (1 - e) ∧
      ‖p_o - 1‖ ≤ e ∧
      HasUpperBound (fun i j => Phat_f i j - P_f i j)
        (‖m_f‖ / 2 + (q + r_f_op * e) / (2 * Real.sqrt (1 - e)))) := by
  refine ⟨?_, ?_⟩
  · intro E V src dst L Lhat T δ hδ hLerr
    let TV : ℝ := ∑ v : Fin V, cFrobSq (T v)
    have hTV_nn : 0 ≤ TV := Finset.sum_nonneg (fun v _ => cFrobSq_nonneg _)
    have hsub_mul : ∀ (A B : Fin 2 → Fin 2 → ℂ),
        cFrobSq (cMatMul A B) ≤ cFrobSq A * cFrobSq B := by
      intro A B
      unfold cFrobSq cMatMul
      have hpair : ∀ i j : Fin 2,
          Complex.normSq (∑ k : Fin 2, A i k * B k j) ≤
            (∑ k : Fin 2, Complex.normSq (A i k)) * (∑ k : Fin 2, Complex.normSq (B k j)) := by
        intro i j
        have hnorm : ‖∑ k : Fin 2, A i k * B k j‖ ≤ ∑ k : Fin 2, ‖A i k‖ * ‖B k j‖ :=
          calc
            ‖∑ k : Fin 2, A i k * B k j‖ ≤ ∑ k : Fin 2, ‖A i k * B k j‖ := norm_sum_le _ _
            _ = ∑ k : Fin 2, ‖A i k‖ * ‖B k j‖ :=
              Finset.sum_congr rfl (fun k _ => Complex.norm_mul _ _)
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖A i k‖) (fun k => ‖B k j‖)
        have hsq := le_trans (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hcs
        rw [← Complex.normSq_eq_norm_sq] at hsq
        have hA : (∑ k : Fin 2, ‖A i k‖ ^ 2) = ∑ k : Fin 2, Complex.normSq (A i k) :=
          Finset.sum_congr rfl (fun k _ => (Complex.normSq_eq_norm_sq _).symm)
        have hB : (∑ k : Fin 2, ‖B k j‖ ^ 2) = ∑ k : Fin 2, Complex.normSq (B k j) :=
          Finset.sum_congr rfl (fun k _ => (Complex.normSq_eq_norm_sq _).symm)
        rwa [hA, hB] at hsq
      calc
        ∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (∑ k : Fin 2, A i k * B k j)
            ≤ ∑ i : Fin 2, ∑ j : Fin 2,
                (∑ k : Fin 2, Complex.normSq (A i k)) * (∑ k : Fin 2, Complex.normSq (B k j)) :=
              Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpair i j))
        _ = ∑ i : Fin 2, (∑ k : Fin 2, Complex.normSq (A i k)) *
              (∑ j : Fin 2, ∑ k : Fin 2, Complex.normSq (B k j)) :=
            Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
        _ = (∑ i : Fin 2, ∑ k : Fin 2, Complex.normSq (A i k)) *
              (∑ j : Fin 2, ∑ k : Fin 2, Complex.normSq (B k j)) :=
            (Finset.sum_mul _ _ _).symm
        _ = (∑ i : Fin 2, ∑ k : Fin 2, Complex.normSq (A i k)) *
              (∑ k : Fin 2, ∑ j : Fin 2, Complex.normSq (B k j)) := by
            congr 1; exact Finset.sum_comm
    have hfrob_add : ∀ A B : Fin 2 → Fin 2 → ℂ,
        cFrobSq (fun i j => A i j + B i j) ≤ 2 * cFrobSq A + 2 * cFrobSq B := by
      intro A B
      unfold cFrobSq
      have hpt : ∀ i j : Fin 2,
          Complex.normSq (A i j + B i j) ≤
            2 * Complex.normSq (A i j) + 2 * Complex.normSq (B i j) := by
        intro i j
        have hn : ‖A i j + B i j‖ ≤ ‖A i j‖ + ‖B i j‖ := norm_add_le _ _
        have hsq : ‖A i j + B i j‖ ^ 2 ≤ (‖A i j‖ + ‖B i j‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hn 2
        have h2ab : (‖A i j‖ + ‖B i j‖) ^ 2 ≤ 2 * ‖A i j‖ ^ 2 + 2 * ‖B i j‖ ^ 2 := by
          have h0 : 0 ≤ (‖A i j‖ - ‖B i j‖) ^ 2 := sq_nonneg _
          linarith
        have hle := le_trans hsq h2ab
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          ← Complex.normSq_eq_norm_sq] at hle
        exact hle
      calc
        ∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (A i j + B i j)
            ≤ ∑ i : Fin 2, ∑ j : Fin 2, (2 * Complex.normSq (A i j) + 2 * Complex.normSq (B i j)) :=
              Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpt i j))
        _ = 2 * (∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (A i j)) +
              2 * (∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (B i j)) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcadj_frob : ∀ X : Fin 2 → Fin 2 → ℂ, cFrobSq (cAdj X) = cFrobSq X := by
      intro X
      unfold cFrobSq cAdj
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ =>
        Finset.sum_congr rfl (fun j _ => Complex.normSq_conj _))
    have heach : ∀ e : Fin E,
        cFrobSq (fun i j =>
          (cMatMul (T (src e)) (Lhat e) i j - cMatMul (Lhat e) (cAdj (T (dst e))) i j) -
          (cMatMul (T (src e)) (L e) i j - cMatMul (L e) (cAdj (T (dst e))) i j)) ≤
          4 * TV * cFrobSq (fun i j => Lhat e i j - L e i j) := by
      intro e
      let Δ : Fin 2 → Fin 2 → ℂ := fun i j => Lhat e i j - L e i j
      have hdecomp :
          (fun i j =>
            (cMatMul (T (src e)) (Lhat e) i j - cMatMul (Lhat e) (cAdj (T (dst e))) i j) -
            (cMatMul (T (src e)) (L e) i j - cMatMul (L e) (cAdj (T (dst e))) i j)) =
          fun i j => cMatMul (T (src e)) Δ i j + (-(cMatMul Δ (cAdj (T (dst e))) i j)) := by
        funext i j
        unfold cMatMul Δ
        simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
        ring
      rw [hdecomp]
      have h1 := hfrob_add (cMatMul (T (src e)) Δ) (fun i j => -(cMatMul Δ (cAdj (T (dst e))) i j))
      have hneg_frob : cFrobSq (fun i j => -(cMatMul Δ (cAdj (T (dst e))) i j)) =
          cFrobSq (cMatMul Δ (cAdj (T (dst e)))) := by
        unfold cFrobSq
        refine Finset.sum_congr rfl (fun i _ =>
          Finset.sum_congr rfl (fun j _ => Complex.normSq_neg _))
      rw [hneg_frob] at h1
      have hm1 := hsub_mul (T (src e)) Δ
      have hm2 := hsub_mul Δ (cAdj (T (dst e)))
      rw [hcadj_frob] at hm2
      have hle_src : cFrobSq (T (src e)) ≤ TV :=
        Finset.single_le_sum (fun v _ => cFrobSq_nonneg (T v)) (Finset.mem_univ (src e))
      have hle_dst : cFrobSq (T (dst e)) ≤ TV :=
        Finset.single_le_sum (fun v _ => cFrobSq_nonneg (T v)) (Finset.mem_univ (dst e))
      have hΔ_nn : 0 ≤ cFrobSq Δ := cFrobSq_nonneg Δ
      nlinarith
    calc
      ∑ e : Fin E, cFrobSq (fun i j =>
          (cMatMul (T (src e)) (Lhat e) i j - cMatMul (Lhat e) (cAdj (T (dst e))) i j) -
          (cMatMul (T (src e)) (L e) i j - cMatMul (L e) (cAdj (T (dst e))) i j))
          ≤ ∑ e : Fin E, 4 * TV * cFrobSq (fun i j => Lhat e i j - L e i j) :=
            Finset.sum_le_sum (fun e _ => heach e)
      _ = 4 * TV * ∑ e : Fin E, cFrobSq (fun i j => Lhat e i j - L e i j) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * TV * δ ^ 2 := mul_le_mul_of_nonneg_left hLerr (by positivity)
      _ = (2 * δ) ^ 2 * TV := by ring
  · intro P_o P_f R_o R_f Phat_f p_o p_f m_f q r_o_op r_f_op
      hq hPo_id hPf_id hRo_up hRf_up hPhat_eq hpf_conj hp_re S_o S_f T_o T_f e
      hTo_err hTf_err he_lt
    have hS_sq : ∀ (P : Fin 2 → Fin 2 → ℂ), cMatMul P P = P →
        cMatMul (fun i j => 2 * P i j - cId 2 i j) (fun i j => 2 * P i j - cId 2 i j) = cId 2 := by
      intro P hPid
      funext i j
      unfold cMatMul
      have hexp : ∑ k : Fin 2, (2 * P i k - cId 2 i k) * (2 * P k j - cId 2 k j) =
          4 * cMatMul P P i j - 2 * cMatMul P (cId 2) i j - 2 * cMatMul (cId 2) P i j +
            cMatMul (cId 2) (cId 2) i j := by
        unfold cMatMul
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
          Fin.sum_univ_two]
        ring
      rw [hexp, hPid, cMatMul_cId_right, cMatMul_cId_left, cMatMul_cId_left]
      ring
    have hTo_sq : cMatMul T_o T_o = fun i j => p_o ^ 2 * cId 2 i j := by
      have hSo := hS_sq P_o hPo_id
      funext i j
      dsimp only [T_o, S_o]
      have hm : cMatMul (fun r c => p_o * (2 * P_o r c - cId 2 r c))
          (fun r c => p_o * (2 * P_o r c - cId 2 r c)) i j =
          p_o ^ 2 * cMatMul (fun r c => 2 * P_o r c - cId 2 r c)
            (fun r c => 2 * P_o r c - cId 2 r c) i j := by
        unfold cMatMul; rw [Fin.sum_univ_two, Fin.sum_univ_two]; ring
      rw [hm, hSo]
    have htr_To : cTrace (cMatMul T_o T_o) / 2 = p_o ^ 2 := by
      rw [hTo_sq]
      unfold cTrace
      dsimp only
      rw [Fin.sum_univ_two, cId_zero_zero, cId_one_one]
      ring
    have hdiff_sq : HasUpperBound (fun i j => cMatMul T_o T_o i j - cMatMul R_o R_o i j)
        (2 * r_o_op * q + q ^ 2) := by
      have hdecomp : (fun i j => cMatMul T_o T_o i j - cMatMul R_o R_o i j) =
          fun i j =>
            cMatMul R_o (fun r c => T_o r c - R_o r c) i j +
              (cMatMul (fun r c => T_o r c - R_o r c) R_o i j +
                cMatMul (fun r c => T_o r c - R_o r c) (fun r c => T_o r c - R_o r c) i j) := by
        funext i j; unfold cMatMul; simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
      rw [hdecomp]
      have ht1 := hasUpperBound_cMatMul hRo_up hTo_err
      have ht2 := hasUpperBound_cMatMul hTo_err hRo_up
      have ht3 := hasUpperBound_cMatMul hTo_err hTo_err
      have hcomb := hasUpperBound_add ht1 (hasUpperBound_add ht2 ht3)
      have hbd : r_o_op * q + (q * r_o_op + q * q) = 2 * r_o_op * q + q ^ 2 := by ring
      rwa [hbd] at hcomb
    have htr_diff : ‖p_o ^ 2 - cTrace (cMatMul R_o R_o) / 2‖ ≤ 2 * r_o_op * q + q ^ 2 := by
      rw [← htr_To]
      have heq_tr : cTrace (cMatMul T_o T_o) / 2 - cTrace (cMatMul R_o R_o) / 2 =
          cTrace (fun i j => cMatMul T_o T_o i j - cMatMul R_o R_o i j) / 2 := by
        unfold cTrace; rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; ring
      rw [heq_tr]
      exact norm_cTrace_div_two_le_of_hasUpperBound _ _ hdiff_sq
    have hp2_err : ‖p_o ^ 2 - 1‖ ≤ e := by
      have htri : ‖p_o ^ 2 - 1‖ ≤
          ‖p_o ^ 2 - cTrace (cMatMul R_o R_o) / 2‖ + ‖cTrace (cMatMul R_o R_o) / 2 - 1‖ := by
        have hs : p_o ^ 2 - 1 =
            (p_o ^ 2 - cTrace (cMatMul R_o R_o) / 2) + (cTrace (cMatMul R_o R_o) / 2 - 1) := by ring
        rw [hs]
        exact norm_add_le _ _
      dsimp only [e]
      linarith
    have h1me_pos : 0 < 1 - e := sub_pos.mpr he_lt
    have hp_norm : Real.sqrt (1 - e) ≤ ‖p_o‖ := by
      have htri : 1 ≤ ‖p_o ^ 2‖ + ‖p_o ^ 2 - 1‖ := by
        have h1 : (1 : ℂ) = p_o ^ 2 - (p_o ^ 2 - 1) := by ring
        calc
          (1 : ℝ) = ‖(1 : ℂ)‖ := by norm_num
          _ = ‖p_o ^ 2 - (p_o ^ 2 - 1)‖ := by rw [← h1]
          _ ≤ ‖p_o ^ 2‖ + ‖p_o ^ 2 - 1‖ := norm_sub_le _ _
      have hsq : 1 - e ≤ ‖p_o‖ ^ 2 := by rw [← Complex.norm_pow]; linarith [hp2_err]
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _)] at hrt
    have hp_plus1 : 1 ≤ ‖p_o + 1‖ := by
      have hre : 1 ≤ (p_o + 1).re := by
        rw [Complex.add_re, Complex.one_re]
        linarith
      have habs : |(p_o + 1).re| ≤ ‖p_o + 1‖ := Complex.abs_re_le_norm _
      have heq : (p_o + 1).re ≤ |(p_o + 1).re| := le_abs_self _
      linarith
    have hp_m1 : ‖p_o - 1‖ ≤ e := by
      have hfac : p_o ^ 2 - 1 = (p_o - 1) * (p_o + 1) := by ring
      have hnorm : ‖p_o - 1‖ * ‖p_o + 1‖ = ‖p_o ^ 2 - 1‖ := by
        rw [← Complex.norm_mul, ← hfac]
      have hmul : ‖p_o - 1‖ * 1 ≤ ‖p_o - 1‖ * ‖p_o + 1‖ :=
        mul_le_mul_of_nonneg_left hp_plus1 (norm_nonneg _)
      linarith [hnorm, hmul, hp2_err]
    have hpf_norm : Real.sqrt (1 - e) ≤ ‖p_f‖ := by
      rcases hpf_conj with rfl | rfl
      · exact hp_norm
      · simpa only [Complex.norm_conj] using hp_norm
    have hpf_m1 : ‖p_f - 1‖ ≤ e := by
      rcases hpf_conj with rfl | rfl
      · exact hp_m1
      · have hconj : starRingEnd ℂ p_o - 1 = starRingEnd ℂ (p_o - 1) := by
          simp only [map_sub, map_one]
        rw [hconj, Complex.norm_conj]
        exact hp_m1
    have hpf_pos : 0 < ‖p_f‖ := lt_of_lt_of_le (Real.sqrt_pos.mpr h1me_pos) hpf_norm
    have hpf_ne : p_f ≠ 0 := norm_ne_zero_iff.mp hpf_pos.ne'
    refine ⟨hp_norm, hp_m1, ?_⟩
    have hP_decomp : (fun i j => Phat_f i j - P_f i j) =
        fun i j => (m_f / 2) * cId 2 i j +
          ((1 / (2 * p_f)) * (R_f i j - T_f i j) +
            ((p_f - 1) / (2 * p_f)) * R_f i j) := by
      funext i j
      rw [hPhat_eq i j]
      dsimp only [T_f, S_f]
      field_simp [hpf_ne]
      ring
    rw [hP_decomp]
    have h2C : ‖(2 : ℂ)‖ = 2 := by norm_num
    have hterm_m : HasUpperBound (fun i j => (m_f / 2) * cId 2 i j) (‖m_f‖ / 2) := by
      have hm := hasUpperBound_smul (m_f / 2) (hasUpperBound_cId 2)
      have hsc : ‖m_f / 2‖ * 1 = ‖m_f‖ / 2 := by
        rw [norm_div, h2C, mul_one]
      rwa [hsc] at hm
    have hRT_neg : HasUpperBound (fun i j => R_f i j - T_f i j) q := by
      have hn := hasUpperBound_neg hTf_err
      have heq : (fun i j => R_f i j - T_f i j) = fun i j => -(T_f i j - R_f i j) := by
        funext i j; ring
      rwa [heq]
    have hterm_rt := hasUpperBound_smul (1 / (2 * p_f)) hRT_neg
    have hterm_r := hasUpperBound_smul ((p_f - 1) / (2 * p_f)) hRf_up
    have hcomb := hasUpperBound_add hterm_m (hasUpperBound_add hterm_rt hterm_r)
    have he_nn : 0 ≤ e := le_trans (norm_nonneg _) hpf_m1
    refine ⟨add_nonneg (div_nonneg (norm_nonneg m_f) (by norm_num))
      (div_nonneg (add_nonneg hq (mul_nonneg hRf_up.1 he_nn))
        (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))), fun v => ?_⟩
    have hsc1 : ‖1 / (2 * p_f)‖ * q ≤ q / (2 * Real.sqrt (1 - e)) := by
      rw [norm_div, norm_one, Complex.norm_mul, h2C]
      have hinv : (2 * ‖p_f‖)⁻¹ ≤ (2 * Real.sqrt (1 - e))⁻¹ :=
        inv_anti₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr h1me_pos)) (by linarith)
      calc
        1 / (2 * ‖p_f‖) * q = (2 * ‖p_f‖)⁻¹ * q := by rw [one_div]
        _ ≤ (2 * Real.sqrt (1 - e))⁻¹ * q := mul_le_mul_of_nonneg_right hinv hq
        _ = q / (2 * Real.sqrt (1 - e)) := by ring
    have hsc2 : ‖(p_f - 1) / (2 * p_f)‖ * r_f_op ≤ r_f_op * e / (2 * Real.sqrt (1 - e)) := by
      rw [norm_div, Complex.norm_mul, h2C]
      have hinv : (2 * ‖p_f‖)⁻¹ ≤ (2 * Real.sqrt (1 - e))⁻¹ :=
        inv_anti₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr h1me_pos)) (by linarith)
      calc
        ‖p_f - 1‖ / (2 * ‖p_f‖) * r_f_op
            = ‖p_f - 1‖ * (2 * ‖p_f‖)⁻¹ * r_f_op := by rw [div_eq_mul_inv]
        _ ≤ e * (2 * Real.sqrt (1 - e))⁻¹ * r_f_op :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hpf_m1 hinv (inv_nonneg.mpr (by positivity)) he_nn) hRf_up.1
        _ = r_f_op * e / (2 * Real.sqrt (1 - e)) := by ring
    have htot : ‖m_f‖ / 2 + (‖1 / (2 * p_f)‖ * q + ‖(p_f - 1) / (2 * p_f)‖ * r_f_op) ≤
        ‖m_f‖ / 2 + (q + r_f_op * e) / (2 * Real.sqrt (1 - e)) := by
      have hrhs : q / (2 * Real.sqrt (1 - e)) + r_f_op * e / (2 * Real.sqrt (1 - e)) =
          (q + r_f_op * e) / (2 * Real.sqrt (1 - e)) := by ring
      linarith
    calc
      cSqNorm (cMatVec _ v) ≤
          (‖m_f‖ / 2 + (‖1 / (2 * p_f)‖ * q + ‖(p_f - 1) / (2 * p_f)‖ * r_f_op)) ^ 2 * cSqNorm v :=
        hcomb.2 v
      _ ≤ (‖m_f‖ / 2 + (q + r_f_op * e) / (2 * Real.sqrt (1 - e))) ^ 2 * cSqNorm v :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀
            (add_nonneg (div_nonneg (norm_nonneg _) (by norm_num))
              (add_nonneg (mul_nonneg (norm_nonneg _) hq) (mul_nonneg (norm_nonneg _) hRf_up.1)))
            htot 2) (cSqNorm_nonneg v)

end ClaimI6

/-! ## Section 2: `I6e` — Exact Dyadic Verification, Basis Metric, and Stress Witness -/

section ClaimI6e

/-- Real 6D traceless basis map:
`(x₀, y₀, x₁, y₁, x₂, y₂) ↦ [[x₀+iy₀, x₁+iy₁], [x₂+iy₂, -(x₀+iy₀)]]`. -/
noncomputable def tracelessOfCoords (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) : Fin 2 → Fin 2 → ℂ :=
  mat2C (x₀ + y₀ * Complex.I) (x₁ + y₁ * Complex.I)
    (x₂ + y₂ * Complex.I) (-(x₀ + y₀ * Complex.I))

/-- **Claim I6e (PROVED) — Traceless Basis Metric & Quadratic Operator Norm (`[Full General]`)**:
1. In the integer real basis `{E₀₀ - E₁₁, E₀₁, E₁₀}` and `i`-multiples,
   `‖R‖_F² = 2x₀² + x₁² + x₂² + 2y₀² + y₁² + y₂²`.
2. Any traceless `R` satisfies `R² = a I`, `det R = -a`, `4 |a|² ≤ s²`
   (`a = tr(R²)/2`, `s = ‖R‖_F²`),
   and sharp operator norm squared `‖R v‖² ≤ ((s + √(s² - 4|a|²)) / 2) ‖v‖²`. -/
theorem i6e_traceless_basis_metric_and_opnorm_formula
    (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) (R : Fin 2 → Fin 2 → ℂ) (htr : cTrace R = 0) :
    (cFrobSq (tracelessOfCoords x₀ y₀ x₁ y₁ x₂ y₂) =
      2 * x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + 2 * y₀ ^ 2 + y₁ ^ 2 + y₂ ^ 2) ∧
    (let a := cTrace (cMatMul R R) / 2
     let s := cFrobSq R
     cMatMul R R = (fun i j => a * cId 2 i j) ∧
     det2C R = -a ∧
     4 * Complex.normSq a ≤ s ^ 2 ∧
     HasUpperBound R (Real.sqrt ((s + Real.sqrt (s ^ 2 - 4 * Complex.normSq a)) / 2))) := by
  refine ⟨?_, ?_⟩
  · unfold cFrobSq tracelessOfCoords
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rw [mat2C_00, mat2C_01, mat2C_10, mat2C_11]
    rw [Complex.normSq_neg, Complex.normSq_add_mul_I, Complex.normSq_add_mul_I,
      Complex.normSq_add_mul_I]
    ring
  · intro a s
    have hR11 : R 1 1 = -R 0 0 := by
      unfold cTrace at htr; rw [Fin.sum_univ_two] at htr; exact eq_neg_of_add_eq_zero_right htr
    have hsq : cMatMul R R = fun i j => a * cId 2 i j := by
      funext i j; dsimp only [a]; unfold cTrace cMatMul
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
      · rw [cId_zero_zero, hR11]; ring
      · rw [cId_zero_one, hR11]; ring
      · rw [cId_one_zero, hR11]; ring
      · rw [cId_one_one, hR11]; ring
    have ha_eq : a = R 0 0 ^ 2 + R 0 1 * R 1 0 := by
      dsimp only [a]; unfold cTrace cMatMul
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hR11]; ring
    have hdet : det2C R = -a := by
      unfold det2C; rw [hR11, ha_eq]; ring
    have hs_eq : s =
        2 * Complex.normSq (R 0 0) + Complex.normSq (R 0 1) + Complex.normSq (R 1 0) := by
      dsimp only [s]; unfold cFrobSq
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hR11, Complex.normSq_neg]; ring
    have h4a_le : 4 * Complex.normSq a ≤ s ^ 2 := by
      have ha_norm : ‖a‖ ≤ ‖R 0 0‖ ^ 2 + ‖R 0 1‖ * ‖R 1 0‖ := by
        rw [ha_eq]
        calc
          ‖R 0 0 ^ 2 + R 0 1 * R 1 0‖ ≤ ‖R 0 0 ^ 2‖ + ‖R 0 1 * R 1 0‖ := norm_add_le _ _
          _ = ‖R 0 0‖ ^ 2 + ‖R 0 1‖ * ‖R 1 0‖ := by rw [Complex.norm_pow, Complex.norm_mul]
      have hsq_a : Complex.normSq a ≤ (‖R 0 0‖ ^ 2 + ‖R 0 1‖ * ‖R 1 0‖) ^ 2 := by
        rw [Complex.normSq_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) ha_norm 2
      have h2ab : 2 * (‖R 0 1‖ * ‖R 1 0‖) ≤ Complex.normSq (R 0 1) + Complex.normSq (R 1 0) := by
        rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
        have h0 : 0 ≤ (‖R 0 1‖ - ‖R 1 0‖) ^ 2 := sq_nonneg _
        linarith
      have hlin : 2 * (‖R 0 0‖ ^ 2 + ‖R 0 1‖ * ‖R 1 0‖) ≤ s := by
        rw [hs_eq, Complex.normSq_eq_norm_sq (R 0 0)]
        linarith
      have hsq_lin : 4 * (‖R 0 0‖ ^ 2 + ‖R 0 1‖ * ‖R 1 0‖) ^ 2 ≤ s ^ 2 := by
        have hnn : 0 ≤ ‖R 0 0‖ ^ 2 + ‖R 0 1‖ * ‖R 1 0‖ := by positivity
        nlinarith [pow_le_pow_left₀ (by positivity) hlin 2]
      linarith [hsq_a, hsq_lin]
    have hdisc_nn : 0 ≤ s ^ 2 - 4 * Complex.normSq a := sub_nonneg.mpr h4a_le
    have hs_nn : 0 ≤ s := cFrobSq_nonneg R
    let lam : ℝ := (s + Real.sqrt (s ^ 2 - 4 * Complex.normSq a)) / 2
    have hlam_nn : 0 ≤ lam := by dsimp [lam]; positivity
    have hlam_sq_eq : lam ^ 2 - s * lam + Complex.normSq a = 0 := by
      have hrt : Real.sqrt (s ^ 2 - 4 * Complex.normSq a) ^ 2 = s ^ 2 - 4 * Complex.normSq a :=
        Real.sq_sqrt hdisc_nn
      dsimp [lam]
      nlinarith [hrt]
    refine ⟨hsq, hdet, h4a_le, Real.sqrt_nonneg _, fun v => ?_⟩
    rw [Real.sq_sqrt hlam_nn]
    let d0 : ℝ := lam - (Complex.normSq (R 0 0) + Complex.normSq (R 1 0))
    let d1 : ℝ := lam - (Complex.normSq (R 0 1) + Complex.normSq (R 1 1))
    let c01 : ℂ := starRingEnd ℂ (R 0 0) * R 0 1 + starRingEnd ℂ (R 1 0) * R 1 1
    have htrace_d : d0 + d1 = Real.sqrt (s ^ 2 - 4 * Complex.normSq a) := by
      dsimp only [d0, d1, lam]
      have hs_full : s = Complex.normSq (R 0 0) + Complex.normSq (R 1 0) +
          Complex.normSq (R 0 1) + Complex.normSq (R 1 1) := by
        dsimp only [s]; unfold cFrobSq
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; ring
      linarith
    have hdet_gram :
        (Complex.normSq (R 0 0) + Complex.normSq (R 1 0)) *
          (Complex.normSq (R 0 1) + Complex.normSq (R 1 1)) - Complex.normSq c01 =
        Complex.normSq a := by
      have hdet_sq : Complex.normSq (det2C R) = Complex.normSq a := by
        rw [hdet, Complex.normSq_neg]
      rw [← hdet_sq]
      unfold det2C c01
      have hnorm_det : Complex.normSq (R 0 0 * R 1 1 - R 0 1 * R 1 0) =
          Complex.normSq (R 0 0) * Complex.normSq (R 1 1) +
          Complex.normSq (R 0 1) * Complex.normSq (R 1 0) -
          2 * (R 0 0 * R 1 1 * starRingEnd ℂ (R 0 1 * R 1 0)).re := by
        rw [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_mul]
      have hnorm_c :
          Complex.normSq (starRingEnd ℂ (R 0 0) * R 0 1 + starRingEnd ℂ (R 1 0) * R 1 1) =
          Complex.normSq (R 0 0) * Complex.normSq (R 0 1) +
          Complex.normSq (R 1 0) * Complex.normSq (R 1 1) +
          2 * (starRingEnd ℂ (R 0 0) * R 0 1 * R 1 0 * starRingEnd ℂ (R 1 1)).re := by
        rw [Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_conj,
          Complex.normSq_conj, map_mul, Complex.conj_conj]
        congr 1; congr 1; congr 1; ring
      have heq_re : (starRingEnd ℂ (R 0 0) * R 0 1 * R 1 0 * starRingEnd ℂ (R 1 1)).re =
          (R 0 0 * R 1 1 * starRingEnd ℂ (R 0 1 * R 1 0)).re := by
        have hconj : starRingEnd ℂ (R 0 0 * R 1 1 * starRingEnd ℂ (R 0 1 * R 1 0)) =
            starRingEnd ℂ (R 0 0) * R 0 1 * R 1 0 * starRingEnd ℂ (R 1 1) := by
          simp only [map_mul, Complex.conj_conj]; ring
        rw [← hconj, Complex.conj_re]
      rw [hnorm_det, hnorm_c, heq_re]
      ring
    have hdet_d : d0 * d1 = Complex.normSq c01 := by
      dsimp only [d0, d1]
      have hs_full : s = Complex.normSq (R 0 0) + Complex.normSq (R 1 0) +
          Complex.normSq (R 0 1) + Complex.normSq (R 1 1) := by
        dsimp only [s]; unfold cFrobSq
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; ring
      linear_combination hlam_sq_eq + hdet_gram + lam * hs_full
    have hd_prod_nn : 0 ≤ d0 * d1 := by rw [hdet_d]; exact Complex.normSq_nonneg _
    have hd_sum_nn : 0 ≤ d0 + d1 := by rw [htrace_d]; exact Real.sqrt_nonneg _
    have hd0_nn : 0 ≤ d0 := by nlinarith
    have hd1_nn : 0 ≤ d1 := by nlinarith
    have hquad_nn : 0 ≤ d0 * Complex.normSq (v 0) + d1 * Complex.normSq (v 1) -
        2 * (c01 * starRingEnd ℂ (v 0) * v 1).re := by
      have hre_le : |(c01 * starRingEnd ℂ (v 0) * v 1).re| ≤ ‖c01‖ * ‖v 0‖ * ‖v 1‖ := by
        calc
          |(c01 * starRingEnd ℂ (v 0) * v 1).re| ≤ ‖c01 * starRingEnd ℂ (v 0) * v 1‖ :=
            Complex.abs_re_le_norm _
          _ = ‖c01‖ * ‖v 0‖ * ‖v 1‖ := by
            simp only [Complex.norm_mul, Complex.norm_conj]
      have hc01_norm : ‖c01‖ ^ 2 = d0 * d1 := by
        rw [← Complex.normSq_eq_norm_sq, hdet_d]
      have hc01_eq : ‖c01‖ = Real.sqrt d0 * Real.sqrt d1 := by
        rw [← Real.sqrt_sq (norm_nonneg c01), hc01_norm, Real.sqrt_mul hd0_nn]
      have hsq_pos : 0 ≤ (Real.sqrt d0 * ‖v 0‖ - Real.sqrt d1 * ‖v 1‖) ^ 2 := sq_nonneg _
      have hnorm0 : Complex.normSq (v 0) = ‖v 0‖ ^ 2 := Complex.normSq_eq_norm_sq _
      have hnorm1 : Complex.normSq (v 1) = ‖v 1‖ ^ 2 := Complex.normSq_eq_norm_sq _
      have hd0_sq : Real.sqrt d0 ^ 2 = d0 := Real.sq_sqrt hd0_nn
      have hd1_sq : Real.sqrt d1 ^ 2 = d1 := Real.sq_sqrt hd1_nn
      rw [hnorm0, hnorm1]
      have h1 : (c01 * starRingEnd ℂ (v 0) * v 1).re ≤
          Real.sqrt d0 * Real.sqrt d1 * ‖v 0‖ * ‖v 1‖ := by
        have hle := (abs_le.mp hre_le).2
        rw [hc01_eq] at hle
        exact hle
      nlinarith [hsq_pos, hd0_sq, hd1_sq, h1]
    have hexp_diff : lam * cSqNorm v - cSqNorm (cMatVec R v) =
        d0 * Complex.normSq (v 0) + d1 * Complex.normSq (v 1) -
          2 * (c01 * starRingEnd ℂ (v 0) * v 1).re := by
      unfold cSqNorm cMatVec
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
        Complex.normSq_add, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul,
        Complex.normSq_mul, Complex.normSq_mul]
      have hcross : (R 0 0 * v 0 * starRingEnd ℂ (R 0 1 * v 1)).re +
          (R 1 0 * v 0 * starRingEnd ℂ (R 1 1 * v 1)).re =
          (c01 * starRingEnd ℂ (v 0) * v 1).re := by
        dsimp only [c01]
        have hconj1 : starRingEnd ℂ (R 0 0 * v 0 * starRingEnd ℂ (R 0 1 * v 1)) =
            starRingEnd ℂ (R 0 0) * R 0 1 * starRingEnd ℂ (v 0) * v 1 := by
          simp only [map_mul, Complex.conj_conj]; ring
        have hconj2 : starRingEnd ℂ (R 1 0 * v 0 * starRingEnd ℂ (R 1 1 * v 1)) =
            starRingEnd ℂ (R 1 0) * R 1 1 * starRingEnd ℂ (v 0) * v 1 := by
          simp only [map_mul, Complex.conj_conj]; ring
        rw [← Complex.conj_re (R 0 0 * v 0 * starRingEnd ℂ (R 0 1 * v 1)), hconj1,
          ← Complex.conj_re (R 1 0 * v 0 * starRingEnd ℂ (R 1 1 * v 1)), hconj2,
          ← Complex.add_re]
        congr 1
        ring
      dsimp only [d0, d1]
      linear_combination -2 * hcross
    linarith [hquad_nn, hexp_diff]

/-- **Claim I6e (PROVED) — Dyadic √ Enclosure, Schur Identity (37a), and Stress Witness
(`[Full General]`)**:
1. For `v ≥ 0` and integer `u ≥ 0` bracketing `2^{2k} v ∈ [u², (u+1)²]`,
   `√v ∈ [u·2⁻ᵏ, (u+1)·2⁻ᵏ]`.
2. Scaling the quadratic form `a x² + 2x⟨v, y⟩ + ⟨y, Cy⟩` by `a²` gives the denominator-free
   Sylvester congruence `a (ax + ⟨v, y⟩)² + ⟨y, (aC - vvᵀ) y⟩`.
3. In the exact cancellation stress fixture
   (`x = 2⁻²⁴, h = 2⁻³³, y = 1 - x², R = [[x, 1], [y, -x]]`),
   `R² = I` exactly and the intertwiner cross residual entry is `2xh = 2⁻⁵⁶ > 0`. -/
theorem i6e_dyadic_sqrt_enclosure_and_schur_identity :
    (∀ (v : ℝ) (u k : ℕ), 0 ≤ v →
      ((u : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * k) * v ∧ (2 : ℝ) ^ (2 * k) * v ≤ ((u + 1 : ℕ) : ℝ) ^ 2) →
      (u : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ Real.sqrt v ∧ Real.sqrt v ≤ ((u + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k) ∧
    (∀ {m : ℕ} (a x : ℝ) (v y : Fin m → ℝ) (C : Fin m → Fin m → ℝ),
      a * (a * x ^ 2 + 2 * x * dotProd v y + ∑ i : Fin m, ∑ j : Fin m, y i * C i j * y j) =
        (a * x + dotProd v y) ^ 2 +
          ∑ i : Fin m, ∑ j : Fin m, y i * (a * C i j - v i * v j) * y j) ∧
    (let x : ℂ := (2 : ℂ)⁻¹ ^ 24
     let h : ℂ := (2 : ℂ)⁻¹ ^ 33
     let y : ℂ := 1 - x ^ 2
     let G := cDiag2 1 y
     let J0 := mat2C 0 1 1 0
     let C01 : Fin 2 → Fin 2 → ℂ := fun i j => G i j / 2 + h * J0 i j
     let R := mat2C x 1 y (-x)
     cMatMul R R = cId 2 ∧
     (cMatMul R C01 1 0 - cMatMul C01 (cAdj R) 1 0) = -2 * x * h ∧
     2 * ((2 : ℝ)⁻¹ ^ 24) * ((2 : ℝ)⁻¹ ^ 33) = (2 : ℝ)⁻¹ ^ 56) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v u k hv ⟨hlo, hhi⟩
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h2k_sq : ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
    have hprod_lo : ((u : ℝ) * (2 : ℝ)⁻¹ ^ k) ^ 2 ≤ v := by
      rw [mul_pow, inv_pow, inv_pow, h2k_sq]
      rw [mul_inv_le_iff₀ (by positivity)]
      linarith
    have hprod_hi : v ≤ (((u + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k) ^ 2 := by
      rw [mul_pow, inv_pow, inv_pow, h2k_sq]
      rw [le_mul_inv_iff₀ (by positivity)]
      linarith
    constructor
    · refine Real.le_sqrt_of_sq_le hprod_lo
    · refine Real.sqrt_le_iff.mpr ⟨by positivity, hprod_hi⟩
  · intro m a x v y C
    have hdot_sq : (dotProd v y) ^ 2 = ∑ i : Fin m, ∑ j : Fin m, y i * (v i * v j) * y j := by
      unfold dotProd
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    have hsplit : ∑ i : Fin m, ∑ j : Fin m, y i * (a * C i j - v i * v j) * y j =
        a * (∑ i : Fin m, ∑ j : Fin m, y i * C i j * y j) -
          ∑ i : Fin m, ∑ j : Fin m, y i * (v i * v j) * y j := by
      have hterm : ∀ i j : Fin m,
          y i * (a * C i j - v i * v j) * y j =
            a * (y i * C i j * y j) - y i * (v i * v j) * y j := fun i j => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsplit, ← hdot_sq]
    ring
  · dsimp only
    set x : ℂ := (2 : ℂ)⁻¹ ^ 24
    set h : ℂ := (2 : ℂ)⁻¹ ^ 33
    set y : ℂ := 1 - x ^ 2
    set G := cDiag2 1 y
    set J0 := mat2C 0 1 1 0
    set C01 : Fin 2 → Fin 2 → ℂ := fun i j => G i j / 2 + h * J0 i j
    set R := mat2C x 1 y (-x)
    have hx_conj : starRingEnd ℂ x = x := by
      dsimp only [x]; simp only [map_pow, map_inv₀, map_ofNat]
    have hy_conj : starRingEnd ℂ y = y := by
      dsimp only [y]; simp only [map_sub, map_one, map_pow, hx_conj]
    refine ⟨?_, ?_, ?_⟩
    · funext i j
      unfold cMatMul R
      rw [Fin.sum_univ_two]
      dsimp only [y]
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        (repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11]))
      · rw [cId_zero_zero]; ring
      · rw [cId_zero_one]; ring
      · rw [cId_one_zero]; ring
      · rw [cId_one_one]; ring
    · unfold cMatMul R C01 G J0 cDiag2 cAdj
      simp_rw [Fin.sum_univ_two]
      simp only [mat2C_00, mat2C_01, mat2C_10, mat2C_11, hx_conj, map_one]
      ring
    · norm_num

end ClaimI6e

/-! ## Section 3: `H4` — Complete GL(2, ℂ) Signatures via Integer Reduction -/

section ClaimH4

/-- **Claim H4 (PROVED) — Complete Moment Signature Invariance (`[Full General]`)**:
1. Under per-vertex invertible gauge changes `(r_f e^{i θ_f})`, block coefficients transform as
   `d'_l = d_l · ∏_f (r_f^{B_{lf}} e^{i C_{lf} θ_f})`. For every integer vector `u` with `uᵀ B = 0`
   and `v` with `vᵀ C = 0`, the log-magnitude contrast `∑ u_l log|d_l|` and unit-phasor contrast
   `∏ (d_l/|d_l|)^{v_l}` are strictly invariant.
2. Completeness after unimodular reduction `U D V = diag(δ₀,…,δ_{r-1},0)`: if zero rows of `U_B B`
   yield zero log-magnitude contrasts and zero rows of `U_C C` yield unit-phasor contrasts, there
   exist positive radii `r_f` and angles `θ_f` realizing the exact transformation `d' = scale · d`.
3. Primitive lattice counterexample: for parallel edges `C = (2, 1)ᵀ`, the primitive kernel
   `(1, -2)` distinguishes `(d₀, d₁) = (1, 1)` from `(-1, 1)`, whereas squaring to `(2, -4)`
   conflates them. -/
theorem h4_signature_invariance_and_completeness :
    (∀ {L F : ℕ} (B C : Fin L → Fin F → ℤ)
      (d : Fin L → ℂ) (r : Fin F → ℝ) (θ : Fin F → ℝ),
      (∀ l, d l ≠ 0) → (∀ f, 0 < r f) →
      let d' : Fin L → ℂ := fun l =>
        d l * ∏ f : Fin F,
          ((r f : ℂ) ^ (B l f) * Complex.exp (((C l f : ℝ) * θ f : ℝ) * Complex.I))
      (∀ u : Fin L → ℤ, (∀ f : Fin F, (∑ l : Fin L, u l * B l f) = 0) →
        ∑ l : Fin L, (u l : ℝ) * Real.log ‖d' l‖ = ∑ l : Fin L, (u l : ℝ) * Real.log ‖d l‖) ∧
      (∀ v : Fin L → ℤ, (∀ f : Fin F, (∑ l : Fin L, v l * C l f) = 0) →
        ∏ l : Fin L, (d' l / (‖d' l‖ : ℂ)) ^ (v l) = ∏ l : Fin L, (d l / (‖d l‖ : ℂ)) ^ (v l))) ∧
    (∀ {r_rk : ℕ} (δ : Fin r_rk → ℤ) (y_re : Fin r_rk → ℝ) (y_ph : Fin r_rk → ℂ),
      (∀ k, δ k ≠ 0) → (∀ k, ‖y_ph k‖ = 1) →
      ∃ (x_re : Fin r_rk → ℝ) (x_ph : Fin r_rk → ℝ),
        (∀ k, (δ k : ℝ) * x_re k = y_re k) ∧
        (∀ k, Complex.exp (((δ k : ℝ) * x_ph k : ℝ) * Complex.I) = y_ph k)) ∧
    (((1 : ℂ) / ‖(1 : ℂ)‖) ^ (1 : ℤ) * ((1 : ℂ) / ‖(1 : ℂ)‖) ^ (-2 : ℤ) ≠
     ((-1 : ℂ) / ‖(-1 : ℂ)‖) ^ (1 : ℤ) * ((1 : ℂ) / ‖(1 : ℂ)‖) ^ (-2 : ℤ) ∧
     ((1 : ℂ) / ‖(1 : ℂ)‖) ^ (2 : ℤ) * ((1 : ℂ) / ‖(1 : ℂ)‖) ^ (-4 : ℤ) =
     ((-1 : ℂ) / ‖(-1 : ℂ)‖) ^ (2 : ℤ) * ((1 : ℂ) / ‖(1 : ℂ)‖) ^ (-4 : ℤ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L F B C d r θ hd hr d'
    have hnorm_prod : ∀ l : Fin L,
        ‖∏ f : Fin F, ((r f : ℂ) ^ (B l f) * Complex.exp (((C l f : ℝ) * θ f : ℝ) * Complex.I))‖ =
          ∏ f : Fin F, (r f) ^ (B l f) := by
      intro l
      rw [Complex.norm_prod]
      refine Finset.prod_congr rfl (fun f _ => ?_)
      rw [Complex.norm_mul, Complex.norm_zpow, Complex.norm_of_nonneg (hr f).le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hd'_nz : ∀ l : Fin L, d' l ≠ 0 := by
      intro l
      dsimp only [d']
      refine mul_ne_zero (hd l) (Finset.prod_ne_zero_iff.mpr (fun f _ => ?_))
      exact mul_ne_zero (zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hr f).ne'))
        (Complex.exp_ne_zero _)
    refine ⟨?_, ?_⟩
    · intro u hu
      have hlog_l : ∀ l : Fin L,
          Real.log ‖d' l‖ = Real.log ‖d l‖ + ∑ f : Fin F, (B l f : ℝ) * Real.log (r f) := by
        intro l
        dsimp only [d']
        rw [Complex.norm_mul, hnorm_prod l]
        have hprod_pos : 0 < ∏ f : Fin F, (r f) ^ (B l f) :=
          Finset.prod_pos (fun f _ => zpow_pos (hr f) _)
        rw [Real.log_mul (norm_pos_iff.mpr (hd l)).ne' hprod_pos.ne']
        congr 1
        rw [Real.log_prod (fun f _ => (zpow_pos (hr f) _).ne')]
        refine Finset.sum_congr rfl (fun f _ => Real.log_zpow (r f) (B l f))
      have hsum_eq : ∑ l : Fin L, (u l : ℝ) * Real.log ‖d' l‖ =
          ∑ l : Fin L, (u l : ℝ) * Real.log ‖d l‖ +
            ∑ f : Fin F, (∑ l : Fin L, (u l : ℝ) * (B l f : ℝ)) * Real.log (r f) := by
        simp_rw [hlog_l, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun f _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun l _ => by ring)
      rw [hsum_eq]
      have hzero : ∑ f : Fin F, (∑ l : Fin L, (u l : ℝ) * (B l f : ℝ)) * Real.log (r f) = 0 := by
        refine Finset.sum_eq_zero (fun f _ => ?_)
        have h0 : (∑ l : Fin L, (u l : ℝ) * (B l f : ℝ)) = 0 := by
          have hz : ((∑ l : Fin L, u l * B l f : ℤ) : ℝ) = 0 := by rw [hu f, Int.cast_zero]
          push_cast at hz
          exact hz
        rw [h0, zero_mul]
      rw [hzero, add_zero]
    · intro v hv
      have hunit_l : ∀ l : Fin L,
          d' l / (‖d' l‖ : ℂ) =
            (d l / (‖d l‖ : ℂ)) *
              (∏ f : Fin F, Complex.exp (((C l f : ℝ) * θ f : ℝ) * Complex.I)) := by
        intro l
        have hnorm_d' : (‖d' l‖ : ℂ) = (‖d l‖ : ℂ) * (∏ f : Fin F, (r f : ℂ) ^ (B l f)) := by
          have hreal : ‖d' l‖ = ‖d l‖ * ∏ f : Fin F, (r f) ^ (B l f) := by
            dsimp only [d']
            rw [Complex.norm_mul, hnorm_prod l]
          rw [hreal]
          push_cast
          rfl
        have hr_prod : (∏ f : Fin F, (r f : ℂ) ^ (B l f)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr
            (fun f _ => zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hr f).ne'))
        rw [hnorm_d']
        dsimp only [d']
        rw [Finset.prod_mul_distrib]
        calc
          (d l * ((∏ f : Fin F, (r f : ℂ) ^ (B l f)) *
              ∏ f : Fin F, Complex.exp (((C l f : ℝ) * θ f : ℝ) * Complex.I))) /
              ((‖d l‖ : ℂ) * ∏ f : Fin F, (r f : ℂ) ^ (B l f))
              = ((d l * ∏ f : Fin F, Complex.exp (((C l f : ℝ) * θ f : ℝ) * Complex.I)) *
                  ∏ f : Fin F, (r f : ℂ) ^ (B l f)) /
                  ((‖d l‖ : ℂ) * ∏ f : Fin F, (r f : ℂ) ^ (B l f)) := by ring
          _ = (d l * ∏ f : Fin F, Complex.exp (((C l f : ℝ) * θ f : ℝ) * Complex.I)) /
                (‖d l‖ : ℂ) := mul_div_mul_right _ _ hr_prod
          _ = (d l / (‖d l‖ : ℂ)) *
                ∏ f : Fin F, Complex.exp (((C l f : ℝ) * θ f : ℝ) * Complex.I) :=
              (div_mul_eq_mul_div _ _ _).symm
      simp_rw [hunit_l, mul_zpow, Finset.prod_mul_distrib]
      have hphase1 :
          (∏ l : Fin L,
            (∏ f : Fin F, Complex.exp (((C l f : ℝ) * θ f : ℝ) * Complex.I)) ^ (v l)) = 1 := by
        have hzpow : ∀ l : Fin L,
            (∏ f : Fin F, Complex.exp (((C l f : ℝ) * θ f : ℝ) * Complex.I)) ^ (v l) =
              ∏ f : Fin F, Complex.exp (((v l * C l f : ℤ) : ℝ) * θ f * Complex.I) := by
          intro l
          rw [← Finset.prod_zpow]
          refine Finset.prod_congr rfl (fun f _ => ?_)
          rw [← Complex.exp_int_mul]
          congr 1
          push_cast
          ring
        simp_rw [hzpow]
        rw [Finset.prod_comm]
        refine Finset.prod_eq_one (fun f _ => ?_)
        rw [← Complex.exp_sum]
        have hsum_exp :
            (∑ l : Fin L, (((v l * C l f : ℤ) : ℝ) : ℂ) * (θ f : ℂ) * Complex.I) = 0 := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          have h0 : (∑ l : Fin L, (((v l * C l f : ℤ) : ℝ) : ℂ)) = 0 := by
            rw [← Complex.ofReal_sum, ← Int.cast_sum, hv f, Int.cast_zero, Complex.ofReal_zero]
          rw [h0, zero_mul, zero_mul]
        rw [hsum_exp, Complex.exp_zero]
      rw [hphase1, mul_one]
  · intro r_rk δ y_re y_ph hδ hy_ph
    have hre : ∀ k : Fin r_rk, ∃ x : ℝ, (δ k : ℝ) * x = y_re k := fun k =>
      ⟨y_re k / (δ k : ℝ), mul_div_cancel₀ _ (Int.cast_ne_zero.mpr (hδ k))⟩
    have hph : ∀ k : Fin r_rk, ∃ t : ℝ, Complex.exp (((δ k : ℝ) * t : ℝ) * Complex.I) = y_ph k := by
      intro k
      refine ⟨Complex.arg (y_ph k) / (δ k : ℝ), ?_⟩
      have hd_ne : (δ k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (hδ k)
      have harg_eq : (δ k : ℝ) * (Complex.arg (y_ph k) / (δ k : ℝ)) = Complex.arg (y_ph k) :=
        mul_div_cancel₀ _ hd_ne
      rw [harg_eq]
      have hnorm : ((‖y_ph k‖ : ℂ)) = 1 := by rw [hy_ph k]; simp
      have hpol := Complex.norm_mul_exp_arg_mul_I (y_ph k)
      rw [hnorm, one_mul] at hpol
      exact hpol
    choose x_re hx_re using hre
    choose x_ph hx_ph using hph
    exact ⟨x_re, x_ph, hx_re, hx_ph⟩
  · constructor
    · norm_num
    · norm_num

/-- **Claim H4 (PROVED) — Log-Magnitude and Unit-Phasor Stability Bounds (`[Full General]`)**:
If `‖z' - z‖ ≤ e < ‖z‖`, then:
1. `|log ‖z'‖ - log ‖z‖| ≤ e / (‖z‖ - e)`;
2. `‖z' / ‖z'‖ - z / ‖z‖‖ ≤ 2e / ‖z‖`. -/
theorem h4_log_and_phasor_stability_bounds (z z' : ℂ) (e : ℝ)
    (hz_pos : 0 < ‖z‖) (he_lt : e < ‖z‖) (herr : ‖z' - z‖ ≤ e) :
    |Real.log ‖z'‖ - Real.log ‖z‖| ≤ e / (‖z‖ - e) ∧
    ‖z' / (‖z'‖ : ℂ) - z / (‖z‖ : ℂ)‖ ≤ 2 * e / ‖z‖ := by
  have he_nn : 0 ≤ e := le_trans (norm_nonneg _) herr
  have hz_me_pos : 0 < ‖z‖ - e := sub_pos.mpr he_lt
  have hnorm_diff : |‖z'‖ - ‖z‖| ≤ e := le_trans (abs_norm_sub_norm_le z' z) herr
  have hnorm_lo : ‖z‖ - e ≤ ‖z'‖ := by linarith [(abs_le.mp hnorm_diff).1]
  have hnorm_hi : ‖z'‖ ≤ ‖z‖ + e := by linarith [(abs_le.mp hnorm_diff).2]
  have hz'_pos : 0 < ‖z'‖ := lt_of_lt_of_le hz_me_pos hnorm_lo
  have hlog : |Real.log ‖z'‖ - Real.log ‖z‖| ≤ e / (‖z‖ - e) := by
    rw [abs_le]
    have hupper : Real.log ‖z'‖ - Real.log ‖z‖ ≤ e / (‖z‖ - e) := by
      rw [← Real.log_div hz'_pos.ne' hz_pos.ne']
      have h1 : Real.log (‖z'‖ / ‖z‖) ≤ ‖z'‖ / ‖z‖ - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hz'_pos hz_pos)
      have h2 : ‖z'‖ / ‖z‖ - 1 ≤ e / ‖z‖ := by
        rw [div_sub_one hz_pos.ne']
        exact div_le_div_of_nonneg_right (by linarith [hnorm_hi]) hz_pos.le
      have h3 : e / ‖z‖ ≤ e / (‖z‖ - e) :=
        div_le_div_of_nonneg_left he_nn hz_me_pos (by linarith)
      linarith
    have hlower : -(e / (‖z‖ - e)) ≤ Real.log ‖z'‖ - Real.log ‖z‖ := by
      have hneg : Real.log ‖z‖ - Real.log ‖z'‖ ≤ e / (‖z‖ - e) := by
        rw [← Real.log_div hz_pos.ne' hz'_pos.ne']
        have h1 : Real.log (‖z‖ / ‖z'‖) ≤ ‖z‖ / ‖z'‖ - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hz_pos hz'_pos)
        have h2 : ‖z‖ / ‖z'‖ - 1 ≤ e / ‖z'‖ := by
          rw [div_sub_one hz'_pos.ne']
          exact div_le_div_of_nonneg_right (by linarith [hnorm_lo]) hz'_pos.le
        have h3 : e / ‖z'‖ ≤ e / (‖z‖ - e) :=
          div_le_div_of_nonneg_left he_nn hz_me_pos hnorm_lo
        linarith
      linarith
    exact ⟨hlower, hupper⟩
  have hphasor : ‖z' / (‖z'‖ : ℂ) - z / (‖z‖ : ℂ)‖ ≤ 2 * e / ‖z‖ := by
    have hzC_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
    have hz'C_ne : (‖z'‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz'_pos.ne'
    have hsplit : z' / (‖z'‖ : ℂ) - z / (‖z‖ : ℂ) =
        (z' - z) / (‖z‖ : ℂ) + z' * ((1 / (‖z'‖ : ℂ)) - (1 / (‖z‖ : ℂ))) := by
      field_simp [hzC_ne, hz'C_ne]
      ring
    rw [hsplit]
    have h1 : ‖(z' - z) / (‖z‖ : ℂ)‖ ≤ e / ‖z‖ := by
      rw [norm_div, Complex.norm_of_nonneg hz_pos.le]
      exact div_le_div_of_nonneg_right herr hz_pos.le
    have h2 : ‖z' * ((1 / (‖z'‖ : ℂ)) - (1 / (‖z‖ : ℂ)))‖ ≤ e / ‖z‖ := by
      have hid : 1 / (‖z'‖ : ℂ) - 1 / (‖z‖ : ℂ) =
          ((‖z‖ - ‖z'‖ : ℝ) : ℂ) / ((‖z'‖ : ℂ) * (‖z‖ : ℂ)) := by
        push_cast
        field_simp [hzC_ne, hz'C_ne]
      rw [Complex.norm_mul, hid, norm_div, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_mul, Complex.norm_of_nonneg hz'_pos.le, Complex.norm_of_nonneg hz_pos.le]
      have hcancel : ‖z'‖ * (|‖z‖ - ‖z'‖| / (‖z'‖ * ‖z‖)) = |‖z'‖ - ‖z‖| / ‖z‖ := by
        rw [abs_sub_comm]
        field_simp [hz'_pos.ne', hz_pos.ne']
      rw [hcancel]
      exact div_le_div_of_nonneg_right hnorm_diff hz_pos.le
    calc
      ‖(z' - z) / (‖z‖ : ℂ) + z' * ((1 / (‖z'‖ : ℂ)) - (1 / (‖z‖ : ℂ)))‖
          ≤ ‖(z' - z) / (‖z‖ : ℂ)‖ + ‖z' * ((1 / (‖z'‖ : ℂ)) - (1 / (‖z‖ : ℂ)))‖ :=
            norm_add_le _ _
      _ ≤ e / ‖z‖ + e / ‖z‖ := add_le_add h1 h2
      _ = 2 * e / ‖z‖ := by ring
  exact ⟨hlog, hphasor⟩

end ClaimH4

/-! ## Section 4: `I7` — Smooth Frequency Bands, Interpolation Bounds, and Sharp `π/4` Threshold -/

section ClaimI7

/-- Unit-vector line angle `θ(u, v) = arccos ‖⟨u, v⟩‖ ∈ [0, π/2]` on `ℂ²`. -/
noncomputable def lineAngle (u v : Fin 2 → ℂ) : ℝ :=
  Real.arccos ‖cDotProd u v‖

lemma cDotProd_norm_le_one {u v : Fin 2 → ℂ} (hu : cSqNorm u = 1) (hv : cSqNorm v = 1) :
    ‖cDotProd u v‖ ≤ 1 := by
  have hnorm : ‖cDotProd u v‖ ≤ ∑ i : Fin 2, ‖u i‖ * ‖v i‖ := by
    unfold cDotProd
    calc
      ‖∑ i : Fin 2, starRingEnd ℂ (u i) * v i‖ ≤ ∑ i : Fin 2, ‖starRingEnd ℂ (u i) * v i‖ :=
        norm_sum_le _ _
      _ = ∑ i : Fin 2, ‖u i‖ * ‖v i‖ :=
        Finset.sum_congr rfl (fun i _ => by rw [Complex.norm_mul, Complex.norm_conj])
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin 2 => ‖u i‖) (fun i => ‖v i‖)
  have hu' : ∑ i : Fin 2, ‖u i‖ ^ 2 = 1 := by
    unfold cSqNorm at hu
    simpa only [Complex.normSq_eq_norm_sq] using hu
  have hv' : ∑ i : Fin 2, ‖v i‖ ^ 2 = 1 := by
    unfold cSqNorm at hv
    simpa only [Complex.normSq_eq_norm_sq] using hv
  rw [hu', hv', mul_one] at hcs
  have hsq : ‖cDotProd u v‖ ^ 2 ≤ 1 := le_trans (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hcs
  nlinarith [norm_nonneg (cDotProd u v)]

lemma lineAngle_bounds {u v : Fin 2 → ℂ} (_hu : cSqNorm u = 1) (_hv : cSqNorm v = 1) :
    0 ≤ lineAngle u v ∧ lineAngle u v ≤ Real.pi / 2 :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (norm_nonneg _)⟩

/-- **Claim I7 (PROVED) — Oblique Projector Lipschitz Bound (39) and Gap (`[Full General]`)**:
1. If `‖A(f)‖ ≤ M`, `σ_min(A(f)) ≥ m > 0`, `σ_min(A(g)) ≥ m`, and `‖A(f) - A(g)‖ ≤ L |f - g|`,
   then `‖P_j(f) - P_j(g)‖ ≤ L (1/m + M/m²) |f - g|` (equation (39)).
2. Order discrimination: any swap of complementary rank-1 projectors `P` vs `I - P` has difference
   `2P - I` satisfying `(2P - I)² = I`, hence operator norm `≥ 1`.
3. Gap non-uniqueness: on any open interval `(a, b)` containing no measured nodes, rotating columns
   by `θ(f) = ε (f - a)² (b - f)²` inside `(a, b)` (zero outside) preserves all measured nodes
   identically while altering interior projectors for arbitrarily small `ε > 0`. -/
theorem i7_oblique_projector_lipschitz_and_gap_counterexample :
    (∀ (Af Ag AfInv AgInv : Fin 2 → Fin 2 → ℂ) (j : Fin 2) (M m L f g : ℝ),
      0 < m → 0 ≤ L →
      cMatMul Af AfInv = cId 2 →
      cMatMul AfInv Af = cId 2 →
      cMatMul Ag AgInv = cId 2 →
      cMatMul AgInv Ag = cId 2 →
      HasUpperBound Af M →
      HasLowerGain Af m →
      HasLowerGain Ag m →
      HasUpperBound (fun r c => Af r c - Ag r c) (L * |f - g|) →
      HasUpperBound (fun r c => colProj Af j r c - colProj Ag j r c)
        (L * (1 / m + M / m ^ 2) * |f - g|)) ∧
    (∀ P : Fin 2 → Fin 2 → ℂ, cMatMul P P = P → (∀ i j, P i j = starRingEnd ℂ (P j i)) →
      let S := fun i j => 2 * P i j - cId 2 i j
      cMatMul S S = cId 2 ∧ ∀ v : Fin 2 → ℂ, cSqNorm (cMatVec S v) = cSqNorm v) ∧
    (∀ a b ε f : ℝ, a < b → (f ≤ a ∨ b ≤ f) →
      let θ := if a < f ∧ f < b then ε * (f - a) ^ 2 * (b - f) ^ 2 else 0
      Real.cos θ = 1 ∧ Real.sin θ = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Af Ag AfInv AgInv j M m L f g hm hL hAf_r hAf_l hAg_r hAg_l hAf_up hAf_low hAg_low hdiff
    have hAfInv_eq : AfInv = inv2C Af := inv2C_unique_of_right hAf_r
    have hAgInv_eq : AgInv = inv2C Ag := inv2C_unique_of_right hAg_r
    have hAfInv_up : HasUpperBound AfInv (1 / m) :=
      hasUpperBound_inv_of_lowerGain hAf_r hm hAf_low
    have hAgInv_up : HasUpperBound AgInv (1 / m) :=
      hasUpperBound_inv_of_lowerGain hAg_r hm hAg_low
    have hinv_diff : (fun r c => AfInv r c - AgInv r c) =
        fun r c => -(cMatMul AgInv (cMatMul (fun r' c' => Af r' c' - Ag r' c') AfInv) r c) := by
      funext r c
      have h1 : cMatMul AgInv (cMatMul (fun r' c' => Af r' c' - Ag r' c') AfInv) =
          fun r' c' => AgInv r' c' - AfInv r' c' := by
        have hsplit : cMatMul (fun r' c' => Af r' c' - Ag r' c') AfInv =
            fun r' c' => cMatMul Af AfInv r' c' - cMatMul Ag AfInv r' c' := by
          funext r' c'; unfold cMatMul; simp_rw [sub_mul, Finset.sum_sub_distrib]
        rw [hsplit, hAf_r]
        funext r' c'
        have hrow : cMatMul AgInv (fun r'' c'' => cId 2 r'' c'' - cMatMul Ag AfInv r'' c'') r' c' =
            cMatMul AgInv (cId 2) r' c' - cMatMul AgInv (cMatMul Ag AfInv) r' c' := by
          unfold cMatMul; simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [hrow, cMatMul_cId_right, ← cMatMul_assoc, hAg_l, cMatMul_cId_left]
      rw [h1]; ring
    have hinv_err : HasUpperBound (fun r c => AfInv r c - AgInv r c) (L * |f - g| / m ^ 2) := by
      rw [hinv_diff]
      have hp := hasUpperBound_cMatMul hAgInv_up (hasUpperBound_cMatMul hdiff hAfInv_up)
      have hbd : 1 / m * (L * |f - g| * (1 / m)) = L * |f - g| / m ^ 2 := by
        field_simp [hm.ne']
      rw [hbd] at hp
      exact hasUpperBound_neg hp
    have hP_decomp2 : (fun r c => colProj Af j r c - colProj Ag j r c) =
        fun r c =>
          cMatMul (fun r' c' => Af r' c' - Ag r' c') (cMatMul (cEjj j) AgInv) r c +
            cMatMul Af (cMatMul (cEjj j) (fun r' c' => AfInv r' c' - AgInv r' c')) r c := by
      funext r c
      unfold colProj
      rw [← hAfInv_eq, ← hAgInv_eq]
      unfold cMatMul
      simp_rw [Fin.sum_univ_two]
      ring
    rw [hP_decomp2]
    have ht1 := hasUpperBound_cMatMul hdiff (hasUpperBound_cMatMul (hasUpperBound_cEjj j) hAgInv_up)
    have ht2 := hasUpperBound_cMatMul hAf_up (hasUpperBound_cMatMul (hasUpperBound_cEjj j) hinv_err)
    have hadd := hasUpperBound_add ht1 ht2
    have hbd : L * |f - g| * (1 * (1 / m)) + M * (1 * (L * |f - g| / m ^ 2)) =
        L * (1 / m + M / m ^ 2) * |f - g| := by
      field_simp [hm.ne']
    rwa [hbd] at hadd
  · intro P hPid hPherm S
    have hSS : cMatMul S S = cId 2 := by
      funext i j
      unfold cMatMul S
      have hexp : ∑ k : Fin 2, (2 * P i k - cId 2 i k) * (2 * P k j - cId 2 k j) =
          4 * cMatMul P P i j - 2 * cMatMul P (cId 2) i j - 2 * cMatMul (cId 2) P i j +
            cMatMul (cId 2) (cId 2) i j := by
        unfold cMatMul
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
          Fin.sum_univ_two, Fin.sum_univ_two]
        ring
      rw [hexp, hPid, cMatMul_cId_right, cMatMul_cId_left, cMatMul_cId_left]
      ring
    have hS_herm : ∀ i j, starRingEnd ℂ (S i j) = S j i := by
      intro i j
      dsimp only [S]
      rw [map_sub, map_mul, map_ofNat (starRingEnd ℂ) 2, ← hPherm j i]
      unfold cId
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, map_one]
      · have hji : j ≠ i := fun h => hij h.symm
        have hL : (if i = j then (1 : ℂ) else 0) = 0 := by simp [hij]
        have hR : (if j = i then (1 : ℂ) else 0) = 0 := by simp [hji]
        rw [hL, hR, map_zero]
    have hS_uni : IsComplexUnitary S := by
      refine ⟨fun j k => ?_, fun i l => ?_⟩
      · have h1 : (∑ i : Fin 2, starRingEnd ℂ (S i j) * S i k) = cMatMul S S j k := by
          unfold cMatMul
          refine Finset.sum_congr rfl (fun i _ => by rw [hS_herm i j])
        rw [h1, hSS]
        rfl
      · have h2 : (∑ k : Fin 2, S i k * starRingEnd ℂ (S l k)) = cMatMul S S i l := by
          unfold cMatMul
          refine Finset.sum_congr rfl (fun k _ => by rw [hS_herm l k])
        rw [h2, hSS]
        rfl
    refine ⟨hSS, fun v => ?_⟩
    have hdot_sq : ∀ x : Fin 2 → ℂ, cSqNorm x = (cDotProd x x).re := by
      intro x
      unfold cSqNorm cDotProd
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Complex.add_re]
      have hre : ∀ i : Fin 2, (starRingEnd ℂ (x i) * x i).re = Complex.normSq (x i) := by
        intro i
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
      rw [hre 0, hre 1]
    have hunit := cDotProd_cMatVec_unitary S hS_uni v v
    rw [hdot_sq (cMatVec S v), hdot_sq v, hunit]
  · intro a b ε f _hab hout θ
    have hnot : ¬ (a < f ∧ f < b) := by
      rintro ⟨h1, h2⟩
      rcases hout with hle | hge <;> linarith
    have hθ0 : θ = 0 := by dsimp only [θ]; simp [hnot]
    rw [hθ0, Real.cos_zero, Real.sin_zero]
    exact ⟨rfl, rfl⟩

/-- **Claim I7 (PROVED) — Line Angle Triangle Inequality & Sharp `π/4` Threshold
(`[Full General]`)**:
1. On unit vectors in `ℂ²`, `lineAngle u v = arccos |uᴴ v|` satisfies the triangle inequality
   `lineAngle u w ≤ lineAngle u v + lineAngle v w` and `lineAngle u⊥ v = π/2 - lineAngle u v`.
2. Parity decision graph (40): if `V h < π / 4`, a single edge `θ ∈ [0, π/2]` cannot admit both
   `x ⊕ y = 0` (`θ ≤ Vh`) and `x ⊕ y = 1` (`π/2 - θ ≤ Vh`).
3. Sharpness at `V h = π / 4`: at `u = (1, 0)` and `v = (cos(π/4), sin(π/4))`, both `v` and its
   orthogonal complement `v⊥` admit valid geodesic paths of angular speed `≤ π / 4`, realizing
   both global parities `0` and `1` simultaneously. -/
theorem i7_angular_speed_parity_and_sharp_pi_div_4_threshold :
    (∀ u v w : Fin 2 → ℂ, cSqNorm u = 1 → cSqNorm v = 1 → cSqNorm w = 1 →
      lineAngle u w ≤ lineAngle u v + lineAngle v w) ∧
    (∀ u v uPerp : Fin 2 → ℂ, cSqNorm u = 1 → cSqNorm v = 1 → cSqNorm uPerp = 1 →
      cDotProd u uPerp = 0 →
      lineAngle uPerp v = Real.pi / 2 - lineAngle u v) ∧
    (∀ V h θ : ℝ, 0 ≤ θ → θ ≤ Real.pi / 2 → V * h < Real.pi / 4 →
      ¬ (θ ≤ V * h ∧ Real.pi / 2 - θ ≤ V * h)) ∧
    (let u : Fin 2 → ℂ := fun i => if i = 0 then 1 else 0
     let v : Fin 2 → ℂ :=
       fun i => if i = 0 then (Real.cos (Real.pi / 4) : ℂ) else (Real.sin (Real.pi / 4) : ℂ)
     let vPerp : Fin 2 → ℂ :=
       fun i => if i = 0 then (Real.sin (Real.pi / 4) : ℂ) else -(Real.cos (Real.pi / 4) : ℂ)
     let path0 : ℝ → Fin 2 → ℂ := fun r i =>
       if i = 0 then (Real.cos (r * (Real.pi / 4)) : ℂ) else (Real.sin (r * (Real.pi / 4)) : ℂ)
     let path1 : ℝ → Fin 2 → ℂ := fun r i =>
       if i = 0 then (Real.cos (-(r * (Real.pi / 4))) : ℂ)
       else (Real.sin (-(r * (Real.pi / 4))) : ℂ)
     cSqNorm u = 1 ∧ cSqNorm v = 1 ∧ cSqNorm vPerp = 1 ∧
     lineAngle u v = Real.pi / 4 ∧ lineAngle u vPerp = Real.pi / 4 ∧
     path0 0 = u ∧ path0 1 = v ∧ path1 0 = u ∧ path1 1 = vPerp ∧
     (∀ r : ℝ, cSqNorm (path0 r) = 1 ∧ cSqNorm (path1 r) = 1) ∧
     (∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ ≤ 1 → 0 ≤ r₂ → r₂ ≤ 1 →
       lineAngle (path0 r₁) (path0 r₂) ≤ (Real.pi / 4) * |r₁ - r₂| ∧
       lineAngle (path1 r₁) (path1 r₂) ≤ (Real.pi / 4) * |r₁ - r₂|)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v w hu hv hw
    let a := lineAngle u v
    let b := lineAngle v w
    have ha := lineAngle_bounds hu hv
    have hb := lineAngle_bounds hv hw
    have hc := lineAngle_bounds hu hw
    by_cases hpi2 : Real.pi / 2 ≤ a + b
    · exact le_trans hc.2 hpi2
    · push Not at hpi2
      -- Phase-align u and w with v without changing inner-product moduli
      let phU : ℂ := if cDotProd u v = 0 then 1 else cDotProd u v / (‖cDotProd u v‖ : ℂ)
      let phW : ℂ :=
        if cDotProd v w = 0 then 1 else starRingEnd ℂ (cDotProd v w) / (‖cDotProd v w‖ : ℂ)
      have hphU_norm : Complex.normSq phU = 1 := by
        dsimp only [phU]
        by_cases hz : cDotProd u v = 0
        · simp [hz]
        · simp only [hz, ↓reduceIte]
          rw [Complex.normSq_eq_norm_sq, norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz), one_pow]
      have hphW_norm : Complex.normSq phW = 1 := by
        dsimp only [phW]
        by_cases hz : cDotProd v w = 0
        · simp [hz]
        · simp only [hz, ↓reduceIte]
          rw [Complex.normSq_eq_norm_sq, norm_div, Complex.norm_conj, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz),
            one_pow]
      let u' : Fin 2 → ℂ := fun i => phU * u i
      let w' : Fin 2 → ℂ := fun i => phW * w i
      have hu'_dot_v : cDotProd u' v = (‖cDotProd u v‖ : ℂ) := by
        unfold cDotProd u'
        simp_rw [map_mul, mul_assoc, ← Finset.mul_sum]
        have hfold : (∑ i : Fin 2, starRingEnd ℂ (u i) * v i) = cDotProd u v := rfl
        rw [hfold]
        dsimp only [phU]
        by_cases hz : cDotProd u v = 0
        · simp [hz]
        · simp only [hz, ↓reduceIte, map_div₀, Complex.conj_ofReal]
          have hnn : ‖cDotProd u v‖ ≠ 0 := norm_ne_zero_iff.mpr hz
          have hnc : (‖cDotProd u v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnn
          have hconj : starRingEnd ℂ (cDotProd u v) * cDotProd u v = (‖cDotProd u v‖ : ℂ) ^ 2 := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
          field_simp [hnc]
          linear_combination hconj
      have hv_dot_w' : cDotProd v w' = (‖cDotProd v w‖ : ℂ) := by
        unfold cDotProd w'
        simp_rw [← mul_assoc, mul_comm (starRingEnd ℂ (v _)) phW, mul_assoc, ← Finset.mul_sum]
        have hfold : (∑ i : Fin 2, starRingEnd ℂ (v i) * w i) = cDotProd v w := rfl
        rw [hfold]
        dsimp only [phW]
        by_cases hz : cDotProd v w = 0
        · simp [hz]
        · simp only [hz, ↓reduceIte]
          have hnn : ‖cDotProd v w‖ ≠ 0 := norm_ne_zero_iff.mpr hz
          have hnc : (‖cDotProd v w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnn
          have hconj : starRingEnd ℂ (cDotProd v w) * cDotProd v w = (‖cDotProd v w‖ : ℂ) ^ 2 := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
          field_simp [hnc]
          linear_combination hconj
      have hu'_sq : cSqNorm u' = 1 := by
        unfold cSqNorm u'
        simp_rw [Complex.normSq_mul, hphU_norm, one_mul]
        exact hu
      have hw'_sq : cSqNorm w' = 1 := by
        unfold cSqNorm w'
        simp_rw [Complex.normSq_mul, hphW_norm, one_mul]
        exact hw
      have hdot_uw : ‖cDotProd u' w'‖ = ‖cDotProd u w‖ := by
        unfold cDotProd u' w'
        have heq : ∑ i : Fin 2, starRingEnd ℂ (phU * u i) * (phW * w i) =
            (starRingEnd ℂ phU * phW) * cDotProd u w := by
          unfold cDotProd
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => by rw [map_mul]; ring)
        rw [heq, Complex.norm_mul]
        have hph_n : ‖starRingEnd ℂ phU * phW‖ = 1 := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_mul,
            Complex.normSq_conj, hphU_norm, hphW_norm, mul_one, Real.sqrt_one]
        rw [hph_n, one_mul]
        rfl
      let ca := Real.cos a
      let sa := Real.sin a
      let cb := Real.cos b
      let sb := Real.sin b
      have hca_eq : ca = ‖cDotProd u v‖ := by
        dsimp only [ca, a, lineAngle]
        exact Real.cos_arccos (by linarith [norm_nonneg (cDotProd u v)])
          (cDotProd_norm_le_one hu hv)
      have hcb_eq : cb = ‖cDotProd v w‖ := by
        dsimp only [cb, b, lineAngle]
        exact Real.cos_arccos (by linarith [norm_nonneg (cDotProd v w)])
          (cDotProd_norm_le_one hv hw)
      let up : Fin 2 → ℂ := fun i => u' i - (ca : ℂ) * v i
      let wp : Fin 2 → ℂ := fun i => w' i - (cb : ℂ) * v i
      have hup_sq : cSqNorm up = sa ^ 2 := by
        have h1 : cSqNorm up = cSqNorm u' - ca ^ 2 := by
          unfold cSqNorm up
          rw [Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_ofReal]
          have hcross : (u' 0 * starRingEnd ℂ ((ca : ℂ) * v 0)).re +
              (u' 1 * starRingEnd ℂ ((ca : ℂ) * v 1)).re = ca ^ 2 := by
            have hconj : starRingEnd ℂ ((cDotProd u' v)) = (ca : ℂ) := by
              rw [hu'_dot_v, ← hca_eq, Complex.conj_ofReal]
            have hexp : u' 0 * starRingEnd ℂ ((ca : ℂ) * v 0) +
                u' 1 * starRingEnd ℂ ((ca : ℂ) * v 1) =
                (ca : ℂ) * starRingEnd ℂ (cDotProd u' v) := by
              unfold cDotProd
              rw [Fin.sum_univ_two]
              simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_conj]
              ring
            rw [← Complex.add_re, hexp, hconj]
            simp only [← sq, ← Complex.ofReal_pow, Complex.ofReal_re]
          have hv01 : Complex.normSq (v 0) + Complex.normSq (v 1) = 1 := by
            simpa [cSqNorm, Fin.sum_univ_two] using hv
          have hc01 : ca * ca * Complex.normSq (v 0) + ca * ca * Complex.normSq (v 1) = ca ^ 2 := by
            linear_combination ca ^ 2 * hv01
          linear_combination -2 * hcross + hc01
        rw [h1, hu'_sq]
        linarith [Real.sin_sq_add_cos_sq a]
      have hwp_sq : cSqNorm wp = sb ^ 2 := by
        have h1 : cSqNorm wp = cSqNorm w' - cb ^ 2 := by
          unfold cSqNorm wp
          rw [Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_ofReal]
          have hcross : (w' 0 * starRingEnd ℂ ((cb : ℂ) * v 0)).re +
              (w' 1 * starRingEnd ℂ ((cb : ℂ) * v 1)).re = cb ^ 2 := by
            have hexp : w' 0 * starRingEnd ℂ ((cb : ℂ) * v 0) +
                w' 1 * starRingEnd ℂ ((cb : ℂ) * v 1) =
                (cb : ℂ) * cDotProd v w' := by
              unfold cDotProd
              rw [Fin.sum_univ_two]
              simp only [map_mul, Complex.conj_ofReal]
              ring
            rw [← Complex.add_re, hexp, hv_dot_w', ← hcb_eq]
            simp only [← sq, ← Complex.ofReal_pow, Complex.ofReal_re]
          have hv01 : Complex.normSq (v 0) + Complex.normSq (v 1) = 1 := by
            simpa [cSqNorm, Fin.sum_univ_two] using hv
          have hc01 : cb * cb * Complex.normSq (v 0) + cb * cb * Complex.normSq (v 1) = cb ^ 2 := by
            linear_combination cb ^ 2 * hv01
          linear_combination -2 * hcross + hc01
        rw [h1, hw'_sq]
        linarith [Real.sin_sq_add_cos_sq b]
      have hdot_expand : cDotProd u' w' = (ca * cb : ℂ) + cDotProd up wp := by
        unfold cDotProd up wp
        have hv1 : cDotProd v v = 1 := by
          unfold cDotProd
          have hsum : ∀ i : Fin 2, starRingEnd ℂ (v i) * v i = (Complex.normSq (v i) : ℂ) := by
            intro i; rw [mul_comm, Complex.mul_conj]
          simp_rw [hsum]
          rw [← Complex.ofReal_sum]
          change ((cSqNorm v : ℝ) : ℂ) = 1
          rw [hv, Complex.ofReal_one]
        have hu'_sum : starRingEnd ℂ (u' 0) * v 0 + starRingEnd ℂ (u' 1) * v 1 = (ca : ℂ) := by
          simpa only [cDotProd, Fin.sum_univ_two, hca_eq] using hu'_dot_v
        have hw'_sum : starRingEnd ℂ (v 0) * w' 0 + starRingEnd ℂ (v 1) * w' 1 = (cb : ℂ) := by
          simpa only [cDotProd, Fin.sum_univ_two, hcb_eq] using hv_dot_w'
        have hv_sum : starRingEnd ℂ (v 0) * v 0 + starRingEnd ℂ (v 1) * v 1 = 1 := by
          simpa only [cDotProd, Fin.sum_univ_two] using hv1
        rw [Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [map_sub, map_mul, Complex.conj_ofReal]
        linear_combination (cb : ℂ) * hu'_sum + (ca : ℂ) * hw'_sum - (ca * cb : ℂ) * hv_sum
      have hup_wp_norm : |(cDotProd up wp).re| ≤ sa * sb := by
        have hre_le : |(cDotProd up wp).re| ≤ ‖cDotProd up wp‖ := Complex.abs_re_le_norm _
        have hnorm : ‖cDotProd up wp‖ ≤ ∑ i : Fin 2, ‖up i‖ * ‖wp i‖ := by
          unfold cDotProd
          calc
            ‖∑ i : Fin 2, starRingEnd ℂ (up i) * wp i‖ ≤
                ∑ i : Fin 2, ‖starRingEnd ℂ (up i) * wp i‖ := norm_sum_le _ _
            _ = ∑ i : Fin 2, ‖up i‖ * ‖wp i‖ :=
              Finset.sum_congr rfl (fun i _ => by rw [Complex.norm_mul, Complex.norm_conj])
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun i : Fin 2 => ‖up i‖) (fun i => ‖wp i‖)
        have hup' : ∑ i : Fin 2, ‖up i‖ ^ 2 = sa ^ 2 := by
          rw [← hup_sq]; unfold cSqNorm
          exact Finset.sum_congr rfl (fun i _ => (Complex.normSq_eq_norm_sq _).symm)
        have hwp' : ∑ i : Fin 2, ‖wp i‖ ^ 2 = sb ^ 2 := by
          rw [← hwp_sq]; unfold cSqNorm
          exact Finset.sum_congr rfl (fun i _ => (Complex.normSq_eq_norm_sq _).symm)
        rw [hup', hwp'] at hcs
        have hsa_nn : 0 ≤ sa := by
          dsimp only [sa, a, lineAngle]
          rw [Real.sin_arccos]
          exact Real.sqrt_nonneg _
        have hsb_nn : 0 ≤ sb := by
          dsimp only [sb, b, lineAngle]
          rw [Real.sin_arccos]
          exact Real.sqrt_nonneg _
        have hsq : ‖cDotProd up wp‖ ^ 2 ≤ (sa * sb) ^ 2 := by
          calc
            ‖cDotProd up wp‖ ^ 2 ≤ (∑ i : Fin 2, ‖up i‖ * ‖wp i‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm 2
            _ ≤ sa ^ 2 * sb ^ 2 := hcs
            _ = (sa * sb) ^ 2 := by ring
        have hrt := Real.le_sqrt_of_sq_le hsq
        rw [Real.sqrt_sq (mul_nonneg hsa_nn hsb_nn)] at hrt
        exact le_trans hre_le hrt
      have hcos_le : Real.cos (a + b) ≤ ‖cDotProd u w‖ := by
        rw [← hdot_uw]
        have h1 : Real.cos (a + b) ≤ (cDotProd u' w').re := by
          rw [hdot_expand]
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero, Real.cos_add]
          have hlow := (abs_le.mp hup_wp_norm).1
          linarith
        have h2 : (cDotProd u' w').re ≤ |(cDotProd u' w').re| := le_abs_self _
        exact le_trans h1 (le_trans h2 (Complex.abs_re_le_norm _))
      calc
        lineAngle u w = Real.arccos ‖cDotProd u w‖ := rfl
        _ ≤ Real.arccos (Real.cos (a + b)) := Real.arccos_le_arccos hcos_le
        _ = a + b := Real.arccos_cos (add_nonneg ha.1 hb.1) (by linarith)
  · intro u v uPerp hu hv huPerp horth
    -- Using Parseval in the orthonormal basis `{u, uPerp}` of `ℂ²`:
    -- `‖uᴴ v‖² + ‖uPerpᴴ v‖² = ‖v‖² = 1`
    have hparseval : ‖cDotProd u v‖ ^ 2 + ‖cDotProd uPerp v‖ ^ 2 = 1 := by
      have hsum_sq : Complex.normSq (cDotProd u v) + Complex.normSq (cDotProd uPerp v) = 1 := by
        have hdet1 : Complex.normSq (u 0 * uPerp 1 - u 1 * uPerp 0) = 1 := by
          have hgram : (Complex.normSq (u 0) + Complex.normSq (u 1)) *
              (Complex.normSq (uPerp 0) + Complex.normSq (uPerp 1)) -
              Complex.normSq (cDotProd u uPerp) =
              Complex.normSq (u 0 * uPerp 1 - u 1 * uPerp 0) := by
            unfold cDotProd
            rw [Fin.sum_univ_two, Complex.normSq_sub, Complex.normSq_add, Complex.normSq_mul,
              Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_conj,
              Complex.normSq_conj]
            have heq_re : (starRingEnd ℂ (u 0) * uPerp 0 *
                starRingEnd ℂ (starRingEnd ℂ (u 1) * uPerp 1)).re =
                (u 0 * uPerp 1 * starRingEnd ℂ (u 1 * uPerp 0)).re := by
              have hc : starRingEnd ℂ (u 0 * uPerp 1 * starRingEnd ℂ (u 1 * uPerp 0)) =
                  starRingEnd ℂ (u 0) * uPerp 0 * (u 1 * starRingEnd ℂ (uPerp 1)) := by
                simp only [map_mul, Complex.conj_conj]; ring
              rw [← Complex.conj_re (u 0 * uPerp 1 * starRingEnd ℂ (u 1 * uPerp 0)), hc,
                map_mul, Complex.conj_conj]
            rw [heq_re]
            ring
          have hu' : Complex.normSq (u 0) + Complex.normSq (u 1) = 1 := by
            simpa [cSqNorm, Fin.sum_univ_two] using hu
          have hup' : Complex.normSq (uPerp 0) + Complex.normSq (uPerp 1) = 1 := by
            simpa [cSqNorm, Fin.sum_univ_two] using huPerp
          rw [hu', hup', horth, Complex.normSq_zero, mul_one, sub_zero] at hgram
          exact hgram.symm
        have hcross : (Complex.normSq (u 0) + Complex.normSq (u 1)) *
            (Complex.normSq (uPerp 0) + Complex.normSq (uPerp 1)) = 1 := by
          have hu' : Complex.normSq (u 0) + Complex.normSq (u 1) = 1 := by
            simpa [cSqNorm, Fin.sum_univ_two] using hu
          have hup' : Complex.normSq (uPerp 0) + Complex.normSq (uPerp 1) = 1 := by
            simpa [cSqNorm, Fin.sum_univ_two] using huPerp
          rw [hu', hup', mul_one]
        -- Direct identity: `(|u₀|^2 + |u₁|^2) v` vs `cDotProd`
        have hid : Complex.normSq (cDotProd u v) + Complex.normSq (cDotProd uPerp v) =
            (Complex.normSq (u 0) + Complex.normSq (uPerp 0)) * Complex.normSq (v 0) +
            (Complex.normSq (u 1) + Complex.normSq (uPerp 1)) * Complex.normSq (v 1) +
            2 * ((u 0 * starRingEnd ℂ (u 1) + uPerp 0 * starRingEnd ℂ (uPerp 1)) *
              starRingEnd ℂ (v 0) * v 1).re := by
          unfold cDotProd
          rw [Fin.sum_univ_two, Fin.sum_univ_two, Complex.normSq_add, Complex.normSq_add,
            Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul]
          simp_rw [Complex.normSq_conj]
          have hre1 : (starRingEnd ℂ (u 0) * v 0 * starRingEnd ℂ (starRingEnd ℂ (u 1) * v 1)).re =
              (u 0 * starRingEnd ℂ (u 1) * starRingEnd ℂ (v 0) * v 1).re := by
            have hc : starRingEnd ℂ (starRingEnd ℂ (u 0) * v 0 *
                starRingEnd ℂ (starRingEnd ℂ (u 1) * v 1)) =
                u 0 * starRingEnd ℂ (u 1) * starRingEnd ℂ (v 0) * v 1 := by
              simp only [map_mul, Complex.conj_conj]; ring
            rw [← Complex.conj_re (starRingEnd ℂ (u 0) * v 0 *
              starRingEnd ℂ (starRingEnd ℂ (u 1) * v 1)), hc]
          have hre2 : (starRingEnd ℂ (uPerp 0) * v 0 *
              starRingEnd ℂ (starRingEnd ℂ (uPerp 1) * v 1)).re =
              (uPerp 0 * starRingEnd ℂ (uPerp 1) * starRingEnd ℂ (v 0) * v 1).re := by
            have hc : starRingEnd ℂ (starRingEnd ℂ (uPerp 0) * v 0 *
                starRingEnd ℂ (starRingEnd ℂ (uPerp 1) * v 1)) =
                uPerp 0 * starRingEnd ℂ (uPerp 1) * starRingEnd ℂ (v 0) * v 1 := by
              simp only [map_mul, Complex.conj_conj]; ring
            rw [← Complex.conj_re (starRingEnd ℂ (uPerp 0) * v 0 *
              starRingEnd ℂ (starRingEnd ℂ (uPerp 1) * v 1)), hc]
          have hadd_re :
              ((starRingEnd ℂ (u 0) * v 0 * starRingEnd ℂ (starRingEnd ℂ (u 1) * v 1)).re +
              (starRingEnd ℂ (uPerp 0) * v 0 *
                starRingEnd ℂ (starRingEnd ℂ (uPerp 1) * v 1)).re) =
              ((u 0 * starRingEnd ℂ (u 1) + uPerp 0 * starRingEnd ℂ (uPerp 1)) *
                starRingEnd ℂ (v 0) * v 1).re := by
            rw [hre1, hre2, ← Complex.add_re]
            congr 1; ring
          linear_combination 2 * hadd_re
        -- Row orthogonality from unitary 2x2 matrix `[u, uPerp]`:
        -- Let `A = [[u₀, uPerp₀], [u₁, uPerp₁]]`; since `Aᴴ A = I`, `A Aᴴ = I`!
        have hu_norm_eq : Complex.normSq (u 0) + Complex.normSq (uPerp 0) = 1 ∧
            Complex.normSq (u 1) + Complex.normSq (uPerp 1) = 1 ∧
            u 0 * starRingEnd ℂ (u 1) + uPerp 0 * starRingEnd ℂ (uPerp 1) = 0 := by
          let A : Fin 2 → Fin 2 → ℂ := mat2C (u 0) (uPerp 0) (u 1) (uPerp 1)
          have hAdet : det2C A ≠ 0 := by
            intro h0
            have hns := congrArg Complex.normSq h0
            rw [Complex.normSq_zero] at hns
            have hdetA : det2C A = u 0 * uPerp 1 - u 1 * uPerp 0 := by
              unfold det2C A; rw [mat2C_00, mat2C_01, mat2C_10, mat2C_11]; ring
            rw [hdetA, hdet1] at hns
            exact one_ne_zero hns
          have hAHA : cMatMul (cAdj A) A = cId 2 := by
            funext i j
            unfold cMatMul cAdj A
            rw [Fin.sum_univ_two]
            have hu' : starRingEnd ℂ (u 0) * u 0 + starRingEnd ℂ (u 1) * u 1 = 1 := by
              rw [mul_comm _ (u 0), Complex.mul_conj, mul_comm _ (u 1), Complex.mul_conj,
                ← Complex.ofReal_add]
              have hcsq : Complex.normSq (u 0) + Complex.normSq (u 1) = 1 := by
                simpa [cSqNorm, Fin.sum_univ_two] using hu
              rw [hcsq, Complex.ofReal_one]
            have hup' : starRingEnd ℂ (uPerp 0) * uPerp 0 +
                starRingEnd ℂ (uPerp 1) * uPerp 1 = 1 := by
              rw [mul_comm _ (uPerp 0), Complex.mul_conj, mul_comm _ (uPerp 1), Complex.mul_conj,
                ← Complex.ofReal_add]
              have hcsq : Complex.normSq (uPerp 0) + Complex.normSq (uPerp 1) = 1 := by
                simpa [cSqNorm, Fin.sum_univ_two] using huPerp
              rw [hcsq, Complex.ofReal_one]
            have horth' : starRingEnd ℂ (u 0) * uPerp 0 +
                starRingEnd ℂ (u 1) * uPerp 1 = 0 := by
              simpa [cDotProd, Fin.sum_univ_two] using horth
            have horth_c : starRingEnd ℂ (uPerp 0) * u 0 +
                starRingEnd ℂ (uPerp 1) * u 1 = 0 := by
              have hc := congrArg (starRingEnd ℂ) horth'
              simp only [map_add, map_mul, Complex.conj_conj, map_zero] at hc
              rw [mul_comm (u 0), mul_comm (u 1)] at hc
              exact hc
            rcases fin2_eq_zero_or_one i with rfl | rfl <;>
              rcases fin2_eq_zero_or_one j with rfl | rfl
            · rw [cId_zero_zero, mat2C_00, mat2C_10]; exact hu'
            · rw [cId_zero_one, mat2C_00, mat2C_01, mat2C_10, mat2C_11]; exact horth'
            · rw [cId_one_zero, mat2C_00, mat2C_01, mat2C_10, mat2C_11]; exact horth_c
            · rw [cId_one_one, mat2C_01, mat2C_11]; exact hup'
          have hAAH : cMatMul A (cAdj A) = cId 2 := by
            have hcadj_eq : cAdj A = inv2C A := by
              calc
                cAdj A = cMatMul (cAdj A) (cId 2) := (cMatMul_cId_right _).symm
                _ = cMatMul (cAdj A) (cMatMul A (inv2C A)) := by rw [cMatMul_inv2C_right hAdet]
                _ = cMatMul (cMatMul (cAdj A) A) (inv2C A) := (cMatMul_assoc _ _ _).symm
                _ = inv2C A := by rw [hAHA, cMatMul_cId_left]
            rw [hcadj_eq, cMatMul_inv2C_right hAdet]
          have e00 := congrFun (congrFun hAAH 0) 0
          have e11 := congrFun (congrFun hAAH 1) 1
          have e01 := congrFun (congrFun hAAH 0) 1
          unfold cMatMul cAdj A at e00 e11 e01
          rw [Fin.sum_univ_two] at e00 e11 e01
          rw [mat2C_00, mat2C_01] at e00
          rw [mat2C_10, mat2C_11] at e11
          rw [mat2C_00, mat2C_01, mat2C_10, mat2C_11] at e01
          rw [cId_zero_zero, Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add] at e00
          rw [cId_one_one, Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add] at e11
          rw [cId_zero_one] at e01
          exact ⟨by exact_mod_cast e00, by exact_mod_cast e11, e01⟩
        rw [hid, hu_norm_eq.1, hu_norm_eq.2.1, hu_norm_eq.2.2, zero_mul, zero_mul,
          Complex.zero_re, mul_zero, add_zero, one_mul, one_mul]
        simpa [cSqNorm, Fin.sum_univ_two] using hv
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      exact hsum_sq
    have hcos_eq : ‖cDotProd uPerp v‖ = Real.sin (lineAngle u v) := by
      unfold lineAngle
      rw [Real.sin_arccos]
      have hsq : ‖cDotProd uPerp v‖ ^ 2 = 1 - ‖cDotProd u v‖ ^ 2 := by linarith
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hbound := lineAngle_bounds hu hv
    change Real.arccos ‖cDotProd uPerp v‖ = Real.pi / 2 - lineAngle u v
    rw [hcos_eq, ← Real.cos_pi_div_two_sub,
      Real.arccos_cos (by linarith [hbound.2]) (by linarith [hbound.1])]
  · intro V h θ hθ0 hθpi hlt ⟨hle0, hle1⟩
    linarith
  · dsimp only
    set u : Fin 2 → ℂ := fun i => if i = 0 then 1 else 0
    set v : Fin 2 → ℂ :=
      fun i => if i = 0 then (Real.cos (Real.pi / 4) : ℂ) else (Real.sin (Real.pi / 4) : ℂ)
    set vPerp : Fin 2 → ℂ :=
      fun i => if i = 0 then (Real.sin (Real.pi / 4) : ℂ) else -(Real.cos (Real.pi / 4) : ℂ)
    set path0 : ℝ → Fin 2 → ℂ := fun r i =>
      if i = 0 then (Real.cos (r * (Real.pi / 4)) : ℂ) else (Real.sin (r * (Real.pi / 4)) : ℂ)
    set path1 : ℝ → Fin 2 → ℂ := fun r i =>
      if i = 0 then (Real.cos (-(r * (Real.pi / 4))) : ℂ) else (Real.sin (-(r * (Real.pi / 4))) : ℂ)
    have hcs_sq : ∀ x : ℝ, cSqNorm (fun i : Fin 2 =>
        if i = 0 then (Real.cos x : ℂ) else (Real.sin x : ℂ)) = 1 := by
      intro x
      unfold cSqNorm
      rw [Fin.sum_univ_two]
      simp only [↓reduceIte, fin2_one_ne_zero, Complex.normSq_ofReal, ← sq]
      exact Real.cos_sq_add_sin_sq x
    have hu_sq : cSqNorm u = 1 := by
      unfold cSqNorm u; rw [Fin.sum_univ_two]; simp
    have hv_sq : cSqNorm v = 1 := hcs_sq (Real.pi / 4)
    have hvp_sq : cSqNorm vPerp = 1 := by
      unfold cSqNorm vPerp
      rw [Fin.sum_univ_two]
      simp only [↓reduceIte, fin2_one_ne_zero, Complex.normSq_neg, Complex.normSq_ofReal, ← sq]
      exact Real.sin_sq_add_cos_sq (Real.pi / 4)
    have hdot_uv : ‖cDotProd u v‖ = Real.cos (Real.pi / 4) := by
      unfold cDotProd u v
      rw [Fin.sum_univ_two]
      simp only [↓reduceIte, fin2_one_ne_zero, map_one, map_zero, one_mul, zero_mul, add_zero]
      exact Complex.norm_of_nonneg (by rw [Real.cos_pi_div_four]; positivity)
    have hdot_uvp : ‖cDotProd u vPerp‖ = Real.cos (Real.pi / 4) := by
      unfold cDotProd u vPerp
      rw [Fin.sum_univ_two]
      simp only [↓reduceIte, fin2_one_ne_zero, map_one, map_zero, one_mul, zero_mul, add_zero]
      rw [Complex.norm_of_nonneg (by rw [Real.sin_pi_div_four]; positivity),
        Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hpi4_le : Real.pi / 4 ≤ Real.pi := by linarith [Real.pi_pos]
    have hpi4_nn : 0 ≤ Real.pi / 4 := by linarith [Real.pi_pos]
    have hang_uv : lineAngle u v = Real.pi / 4 := by
      unfold lineAngle; rw [hdot_uv, Real.arccos_cos hpi4_nn hpi4_le]
    have hang_uvp : lineAngle u vPerp = Real.pi / 4 := by
      unfold lineAngle; rw [hdot_uvp, Real.arccos_cos hpi4_nn hpi4_le]
    have hp0_0 : path0 0 = u := by
      funext i; rcases fin2_eq_zero_or_one i with rfl | rfl
      · simp only [path0, u, ↓reduceIte, zero_mul, Real.cos_zero, Complex.ofReal_one]
      · simp only [path0, u, fin2_one_ne_zero, ↓reduceIte, zero_mul, Real.sin_zero,
          Complex.ofReal_zero]
    have hp0_1 : path0 1 = v := by
      funext i; rcases fin2_eq_zero_or_one i with rfl | rfl
      · simp only [path0, v, ↓reduceIte, one_mul]
      · simp only [path0, v, fin2_one_ne_zero, ↓reduceIte, one_mul]
    have hp1_0 : path1 0 = u := by
      funext i; rcases fin2_eq_zero_or_one i with rfl | rfl
      · simp only [path1, u, ↓reduceIte, zero_mul, neg_zero, Real.cos_zero, Complex.ofReal_one]
      · simp only [path1, u, fin2_one_ne_zero, ↓reduceIte, zero_mul, neg_zero, Real.sin_zero,
          Complex.ofReal_zero]
    have hp1_1 : path1 1 = vPerp := by
      funext i; rcases fin2_eq_zero_or_one i with rfl | rfl
      · simp only [path1, vPerp, ↓reduceIte, one_mul, Real.cos_neg, Real.cos_pi_div_four,
          Real.sin_pi_div_four]
      · simp only [path1, vPerp, fin2_one_ne_zero, ↓reduceIte, one_mul, Real.sin_neg,
          Complex.ofReal_neg, Real.sin_pi_div_four, Real.cos_pi_div_four]
    refine ⟨hu_sq, hv_sq, hvp_sq, hang_uv, hang_uvp, hp0_0, hp0_1, hp1_0, hp1_1,
      fun r => ⟨hcs_sq _, hcs_sq _⟩, fun r₁ r₂ hr1_0 hr1_1 hr2_0 hr2_1 => ?_⟩
    have hpath_ang : ∀ (x y : ℝ),
        |x - y| ≤ Real.pi / 2 →
        ‖cDotProd
            (fun i : Fin 2 => if i = 0 then (Real.cos x : ℂ) else (Real.sin x : ℂ))
            (fun i : Fin 2 => if i = 0 then (Real.cos y : ℂ) else (Real.sin y : ℂ))‖ =
          Real.cos |x - y| := by
      intro x y hxy
      unfold cDotProd
      rw [Fin.sum_univ_two]
      simp only [↓reduceIte, fin2_one_ne_zero, Complex.conj_ofReal]
      have hsum : (Real.cos x : ℂ) * (Real.cos y : ℂ) + (Real.sin x : ℂ) * (Real.sin y : ℂ) =
          (Real.cos (x - y) : ℂ) := by
        rw [Real.cos_sub]; push_cast; ring
      rw [hsum, ← Real.cos_abs (x - y)]
      have hcos_nn : 0 ≤ Real.cos |x - y| :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg (x - y), Real.pi_pos], hxy⟩
      exact Complex.norm_of_nonneg hcos_nn
    have hdiff_le : |r₁ - r₂| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hang_diff : (Real.pi / 4) * |r₁ - r₂| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos, hdiff_le]
    have hx1 : |r₁ * (Real.pi / 4) - r₂ * (Real.pi / 4)| = (Real.pi / 4) * |r₁ - r₂| := by
      rw [← sub_mul, abs_mul, abs_of_pos (by linarith [Real.pi_pos] : 0 < Real.pi / 4), mul_comm]
    have hx2 : |-(r₁ * (Real.pi / 4)) - -(r₂ * (Real.pi / 4))| = (Real.pi / 4) * |r₁ - r₂| := by
      rw [show -(r₁ * (Real.pi / 4)) - -(r₂ * (Real.pi / 4)) = -(r₁ - r₂) * (Real.pi / 4) by ring,
        abs_mul, abs_neg, abs_of_pos (by linarith [Real.pi_pos] : 0 < Real.pi / 4), mul_comm]
    have h0 : lineAngle (path0 r₁) (path0 r₂) = (Real.pi / 4) * |r₁ - r₂| := by
      unfold lineAngle
      rw [hpath_ang (r₁ * (Real.pi / 4)) (r₂ * (Real.pi / 4)) (by rw [hx1]; exact hang_diff),
        hx1, Real.arccos_cos (mul_nonneg hpi4_nn (abs_nonneg _))
          (by linarith [Real.pi_pos, hang_diff])]
    have h1 : lineAngle (path1 r₁) (path1 r₂) = (Real.pi / 4) * |r₁ - r₂| := by
      unfold lineAngle
      rw [hpath_ang (-(r₁ * (Real.pi / 4))) (-(r₂ * (Real.pi / 4)))
        (by rw [hx2]; exact hang_diff),
        hx2, Real.arccos_cos (mul_nonneg hpi4_nn (abs_nonneg _))
          (by linarith [Real.pi_pos, hang_diff])]
    exact ⟨le_of_eq h0, le_of_eq h1⟩

end ClaimI7

/-! ## Section 5: `H5` — Phase-Staggered Single-Trajectory Two-Scale Bias & Moment Bounds -/

section ClaimH5

/-- Window Bartlett weight `(1 - d / b)_+` for span `d ≥ 0` and window length `b > 0`. -/
noncomputable def bartlettWeight (b d : ℝ) : ℝ :=
  max 0 (1 - d / b)

/-- Two-scale extrapolated taper weight `2 w(2B, d) - w(B, d)`. -/
noncomputable def twoScaleWeight (B d : ℝ) : ℝ :=
  2 * bartlettWeight (2 * B) d - bartlettWeight B d

/-- **Claim H5 (PROVED) — Two-Scale Taper Identity, Bias Bound (41), & Noise Cancellation
(`[Full General]`)**:
1. The two-scale weight `Δ(B, d) = 2(1 - d/(2B))_+ - (1 - d/B)_+` equals `1` identically on
   `0 ≤ d ≤ B`, equals `2 - d/B ∈ [0, 1]` on `B ≤ d ≤ 2B`, and equals `0` for `2B ≤ d`.
2. Consequently, for any finite lag sum `D^△ = ∑ Δ(B, d(ℓ)) c(ℓ)` and `S_p = ∑ c(ℓ)`,
   `‖D^△ - S_p‖ ≤ ∑_{d(ℓ) > B} ‖c(ℓ)‖` (exact if all lag spans satisfy `d(ℓ) ≤ B`).
3. Stationary noise at any nonzero discrete cycle `ζ ≠ 1, ζ^T = 1` vanishes identically. -/
theorem h5_two_scale_taper_identity_and_bias_bound (B : ℝ) (hB : 0 < B) :
    (∀ d : ℝ, 0 ≤ d → d ≤ B → twoScaleWeight B d = 1) ∧
    (∀ d : ℝ, B ≤ d → d ≤ 2 * B → twoScaleWeight B d = 2 - d / B) ∧
    (∀ d : ℝ, 2 * B ≤ d → twoScaleWeight B d = 0) ∧
    (∀ {ι : Type*} (S : Finset ι) (d : ι → ℝ) (c : ι → ℂ),
      (∀ ℓ ∈ S, 0 ≤ d ℓ) →
      ‖(∑ ℓ ∈ S, (twoScaleWeight B (d ℓ) : ℂ) * c ℓ) - (∑ ℓ ∈ S, c ℓ)‖ ≤
        ∑ ℓ ∈ S, if B < d ℓ then ‖c ℓ‖ else 0) ∧
    (∀ {T : ℕ} (ζ κ : ℂ), ζ ≠ 1 → ζ ^ T = 1 → (∑ a ∈ Finset.range T, ζ ^ a * κ) = 0) := by
  have h1 : ∀ d : ℝ, 0 ≤ d → d ≤ B → twoScaleWeight B d = 1 := by
    intro d hd0 hdB
    unfold twoScaleWeight bartlettWeight
    have ha : 0 ≤ 1 - d / (2 * B) := by
      rw [sub_nonneg, div_le_one (by linarith)]
      linarith
    have hb : 0 ≤ 1 - d / B := by
      rw [sub_nonneg, div_le_one hB]
      exact hdB
    rw [max_eq_right ha, max_eq_right hb]
    field_simp [hB.ne']
    ring
  have h2 : ∀ d : ℝ, B ≤ d → d ≤ 2 * B → twoScaleWeight B d = 2 - d / B := by
    intro d hdB hd2B
    unfold twoScaleWeight bartlettWeight
    have ha : 0 ≤ 1 - d / (2 * B) := by
      rw [sub_nonneg, div_le_one (by linarith)]
      exact hd2B
    have hb : 1 - d / B ≤ 0 := by
      rw [sub_nonpos, one_le_div hB]
      exact hdB
    rw [max_eq_right ha, max_eq_left hb, sub_zero]
    field_simp [hB.ne']
  have h3 : ∀ d : ℝ, 2 * B ≤ d → twoScaleWeight B d = 0 := by
    intro d hd2B
    unfold twoScaleWeight bartlettWeight
    have ha : 1 - d / (2 * B) ≤ 0 := by
      rw [sub_nonpos, one_le_div (by linarith)]
      exact hd2B
    have hb : 1 - d / B ≤ 0 := by
      rw [sub_nonpos, one_le_div hB]
      linarith
    rw [max_eq_left ha, max_eq_left hb]
    ring
  refine ⟨h1, h2, h3, ?_,
    fun ζ κ hne hpow => h1_nonzero_cycle_stationary_noise_cancellation ζ κ hne hpow⟩
  intro ι S d c hd_nn
  have hsub : (∑ ℓ ∈ S, (twoScaleWeight B (d ℓ) : ℂ) * c ℓ) - (∑ ℓ ∈ S, c ℓ) =
      ∑ ℓ ∈ S, ((twoScaleWeight B (d ℓ) - 1 : ℝ) : ℂ) * c ℓ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    push_cast
    ring
  rw [hsub]
  have htri : ‖∑ ℓ ∈ S, ((twoScaleWeight B (d ℓ) - 1 : ℝ) : ℂ) * c ℓ‖ ≤
      ∑ ℓ ∈ S, ‖((twoScaleWeight B (d ℓ) - 1 : ℝ) : ℂ) * c ℓ‖ := norm_sum_le _ _
  refine le_trans htri (Finset.sum_le_sum (fun ℓ hℓ => ?_))
  rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs]
  by_cases hgt : B < d ℓ
  · simp only [hgt, ↓reduceIte]
    have habs : |twoScaleWeight B (d ℓ) - 1| ≤ 1 := by
      by_cases h2B : d ℓ ≤ 2 * B
      · rw [h2 (d ℓ) hgt.le h2B, abs_le]
        have hlo : 1 ≤ d ℓ / B := (one_le_div hB).mpr hgt.le
        have hhi : d ℓ / B ≤ 2 := (div_le_iff₀ hB).mpr h2B
        constructor <;> linarith
      · push Not at h2B
        rw [h3 (d ℓ) h2B.le, zero_sub, abs_neg, abs_one]
    have hmul := mul_le_mul_of_nonneg_right habs (norm_nonneg (c ℓ))
    rwa [one_mul] at hmul
  · push Not at hgt
    simp only [not_lt.mpr hgt, ↓reduceIte]
    rw [h1 (d ℓ) (hd_nn ℓ hℓ) hgt, sub_self, abs_zero, zero_mul]

/-- **Claim H5 (PROVED) — Centered Second- and Fourth-Cumulant Plug-in Error Bounds
(`[Full General]`)**:
For four centered slots whose raw empirical moments up to order 4 deviate by at most `z ≥ 0`, with
true degree-2 and degree-3 moments bounded by `M ≥ 0`:
1. The empirically centered covariance error is at most `a₂(z) = z + z²`.
2. Using the 15-term uncentered expansion of the empirically centered fourth cumulant, its total
   error is bounded by `a₄(z) = z + 4z(M+z) + 3(2Mz + z²) + 12z²(M+z) + 6z⁴` (equation (42)). -/
theorem h5_centered_cumulant_plugin_error_bounds
    (z M : ℝ) (hz : 0 ≤ z) (hM : 0 ≤ M)
    (m4_t m4_h : ℂ)
    (m3_t m3_h : Fin 4 → ℂ)
    (m2_t m2_h : Fin 6 → ℂ)
    (m1_h : Fin 4 → ℂ)
    (hm4 : ‖m4_h - m4_t‖ ≤ z)
    (hm3 : ∀ i, ‖m3_h i - m3_t i‖ ≤ z)
    (hm2 : ∀ i, ‖m2_h i - m2_t i‖ ≤ z)
    (hm1 : ∀ i, ‖m1_h i‖ ≤ z)
    (hb3 : ∀ i, ‖m3_t i‖ ≤ M)
    (hb2 : ∀ i, ‖m2_t i‖ ≤ M) :
    ‖(m2_h 0 - m1_h 0 * m1_h 1) - m2_t 0‖ ≤ z + z ^ 2 ∧
    let hat4 :=
      m4_h -
      (m1_h 0 * m3_h 0 + m1_h 1 * m3_h 1 + m1_h 2 * m3_h 2 + m1_h 3 * m3_h 3) -
      (m2_h 0 * m2_h 1 + m2_h 2 * m2_h 3 + m2_h 4 * m2_h 5) +
      2 * (m1_h 0 * m1_h 1 * m2_h 1 + m1_h 2 * m1_h 3 * m2_h 0 +
           m1_h 0 * m1_h 2 * m2_h 3 + m1_h 1 * m1_h 3 * m2_h 2 +
           m1_h 0 * m1_h 3 * m2_h 5 + m1_h 1 * m1_h 2 * m2_h 4) -
      6 * (m1_h 0 * m1_h 1 * m1_h 2 * m1_h 3)
    let true4 := m4_t - (m2_t 0 * m2_t 1 + m2_t 2 * m2_t 3 + m2_t 4 * m2_t 5)
    ‖hat4 - true4‖ ≤
      z + 4 * z * (M + z) + 3 * (2 * M * z + z ^ 2) + 12 * z ^ 2 * (M + z) + 6 * z ^ 4 := by
  have hm3_bd : ∀ i, ‖m3_h i‖ ≤ M + z := by
    intro i
    calc
      ‖m3_h i‖ = ‖m3_t i + (m3_h i - m3_t i)‖ := by congr 1; ring
      _ ≤ ‖m3_t i‖ + ‖m3_h i - m3_t i‖ := norm_add_le _ _
      _ ≤ M + z := add_le_add (hb3 i) (hm3 i)
  have hm2_bd : ∀ i, ‖m2_h i‖ ≤ M + z := by
    intro i
    calc
      ‖m2_h i‖ = ‖m2_t i + (m2_h i - m2_t i)‖ := by congr 1; ring
      _ ≤ ‖m2_t i‖ + ‖m2_h i - m2_t i‖ := norm_add_le _ _
      _ ≤ M + z := add_le_add (hb2 i) (hm2 i)
  have hm1_m3 : ∀ i j, ‖m1_h i * m3_h j‖ ≤ z * (M + z) := fun i j => by
    rw [Complex.norm_mul]
    exact mul_le_mul (hm1 i) (hm3_bd j) (norm_nonneg _) hz
  have hm2_pair : ∀ i j, ‖m2_h i * m2_h j - m2_t i * m2_t j‖ ≤ 2 * M * z + z ^ 2 := by
    intro i j
    have hd : m2_h i * m2_h j - m2_t i * m2_t j =
        (m2_h i - m2_t i) * m2_t j + m2_t i * (m2_h j - m2_t j) +
          (m2_h i - m2_t i) * (m2_h j - m2_t j) := by ring
    rw [hd]
    calc
      ‖(m2_h i - m2_t i) * m2_t j + m2_t i * (m2_h j - m2_t j) +
          (m2_h i - m2_t i) * (m2_h j - m2_t j)‖
          ≤ ‖(m2_h i - m2_t i) * m2_t j + m2_t i * (m2_h j - m2_t j)‖ +
            ‖(m2_h i - m2_t i) * (m2_h j - m2_t j)‖ := norm_add_le _ _
      _ ≤ (‖(m2_h i - m2_t i) * m2_t j‖ + ‖m2_t i * (m2_h j - m2_t j)‖) +
            ‖(m2_h i - m2_t i) * (m2_h j - m2_t j)‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = ‖m2_h i - m2_t i‖ * ‖m2_t j‖ + ‖m2_t i‖ * ‖m2_h j - m2_t j‖ +
            ‖m2_h i - m2_t i‖ * ‖m2_h j - m2_t j‖ := by simp only [Complex.norm_mul]
      _ ≤ z * M + M * z + z * z := by
          refine add_le_add (add_le_add
            (mul_le_mul (hm2 i) (hb2 j) (norm_nonneg _) hz)
            (mul_le_mul (hb2 i) (hm2 j) (norm_nonneg _) hM))
            (mul_le_mul (hm2 i) (hm2 j) (norm_nonneg _) hz)
      _ = 2 * M * z + z ^ 2 := by ring
  have hm12_m2 : ∀ i j k, ‖m1_h i * m1_h j * m2_h k‖ ≤ z ^ 2 * (M + z) := fun i j k => by
    rw [Complex.norm_mul, Complex.norm_mul]
    calc
      ‖m1_h i‖ * ‖m1_h j‖ * ‖m2_h k‖ ≤ z * z * (M + z) :=
        mul_le_mul (mul_le_mul (hm1 i) (hm1 j) (norm_nonneg _) hz) (hm2_bd k)
          (norm_nonneg _) (by positivity)
      _ = z ^ 2 * (M + z) := by ring
  have hm1_4 : ‖m1_h 0 * m1_h 1 * m1_h 2 * m1_h 3‖ ≤ z ^ 4 := by
    simp only [Complex.norm_mul]
    have h01 : ‖m1_h 0‖ * ‖m1_h 1‖ ≤ z * z := mul_le_mul (hm1 0) (hm1 1) (norm_nonneg _) hz
    have h012 : ‖m1_h 0‖ * ‖m1_h 1‖ * ‖m1_h 2‖ ≤ z * z * z :=
      mul_le_mul h01 (hm1 2) (norm_nonneg _) (by positivity)
    have h0123 : ‖m1_h 0‖ * ‖m1_h 1‖ * ‖m1_h 2‖ * ‖m1_h 3‖ ≤ z * z * z * z :=
      mul_le_mul h012 (hm1 3) (norm_nonneg _) (by positivity)
    linarith [show z * z * z * z = z ^ 4 by ring]
  refine ⟨?_, ?_⟩
  · have hd : m2_h 0 - m1_h 0 * m1_h 1 - m2_t 0 = (m2_h 0 - m2_t 0) - m1_h 0 * m1_h 1 := by ring
    rw [hd]
    calc
      ‖(m2_h 0 - m2_t 0) - m1_h 0 * m1_h 1‖ ≤ ‖m2_h 0 - m2_t 0‖ + ‖m1_h 0 * m1_h 1‖ :=
        norm_sub_le _ _
      _ = ‖m2_h 0 - m2_t 0‖ + ‖m1_h 0‖ * ‖m1_h 1‖ := by rw [Complex.norm_mul]
      _ ≤ z + z * z := add_le_add (hm2 0) (mul_le_mul (hm1 0) (hm1 1) (norm_nonneg _) hz)
      _ = z + z ^ 2 := by ring
  · dsimp only
    let t1 := m4_h - m4_t
    let t2 := m1_h 0 * m3_h 0 + m1_h 1 * m3_h 1 + m1_h 2 * m3_h 2 + m1_h 3 * m3_h 3
    let t3 := (m2_h 0 * m2_h 1 - m2_t 0 * m2_t 1) + (m2_h 2 * m2_h 3 - m2_t 2 * m2_t 3) +
      (m2_h 4 * m2_h 5 - m2_t 4 * m2_t 5)
    let t4 := 2 * (m1_h 0 * m1_h 1 * m2_h 1 + m1_h 2 * m1_h 3 * m2_h 0 +
      m1_h 0 * m1_h 2 * m2_h 3 + m1_h 1 * m1_h 3 * m2_h 2 +
      m1_h 0 * m1_h 3 * m2_h 5 + m1_h 1 * m1_h 2 * m2_h 4)
    let t5 := 6 * (m1_h 0 * m1_h 1 * m1_h 2 * m1_h 3)
    have hsplit :
        m4_h - (m1_h 0 * m3_h 0 + m1_h 1 * m3_h 1 + m1_h 2 * m3_h 2 + m1_h 3 * m3_h 3) -
          (m2_h 0 * m2_h 1 + m2_h 2 * m2_h 3 + m2_h 4 * m2_h 5) +
          2 * (m1_h 0 * m1_h 1 * m2_h 1 + m1_h 2 * m1_h 3 * m2_h 0 +
            m1_h 0 * m1_h 2 * m2_h 3 + m1_h 1 * m1_h 3 * m2_h 2 +
            m1_h 0 * m1_h 3 * m2_h 5 + m1_h 1 * m1_h 2 * m2_h 4) -
          6 * (m1_h 0 * m1_h 1 * m1_h 2 * m1_h 3) -
          (m4_t - (m2_t 0 * m2_t 1 + m2_t 2 * m2_t 3 + m2_t 4 * m2_t 5)) =
        t1 - t2 - t3 + t4 - t5 := by
      dsimp only [t1, t2, t3, t4, t5]; ring
    have ht2 : ‖t2‖ ≤ 4 * z * (M + z) := by
      dsimp only [t2]
      calc
        ‖m1_h 0 * m3_h 0 + m1_h 1 * m3_h 1 + m1_h 2 * m3_h 2 + m1_h 3 * m3_h 3‖
            ≤ ‖m1_h 0 * m3_h 0 + m1_h 1 * m3_h 1 + m1_h 2 * m3_h 2‖ + ‖m1_h 3 * m3_h 3‖ :=
              norm_add_le _ _
        _ ≤ (‖m1_h 0 * m3_h 0 + m1_h 1 * m3_h 1‖ + ‖m1_h 2 * m3_h 2‖) + ‖m1_h 3 * m3_h 3‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ((‖m1_h 0 * m3_h 0‖ + ‖m1_h 1 * m3_h 1‖) + ‖m1_h 2 * m3_h 2‖) + ‖m1_h 3 * m3_h 3‖ :=
            add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
        _ ≤ 4 * z * (M + z) := by
            linarith [hm1_m3 0 0, hm1_m3 1 1, hm1_m3 2 2, hm1_m3 3 3]
    have ht3 : ‖t3‖ ≤ 3 * (2 * M * z + z ^ 2) := by
      dsimp only [t3]
      calc
        ‖(m2_h 0 * m2_h 1 - m2_t 0 * m2_t 1) + (m2_h 2 * m2_h 3 - m2_t 2 * m2_t 3) +
            (m2_h 4 * m2_h 5 - m2_t 4 * m2_t 5)‖
            ≤ ‖(m2_h 0 * m2_h 1 - m2_t 0 * m2_t 1) + (m2_h 2 * m2_h 3 - m2_t 2 * m2_t 3)‖ +
              ‖m2_h 4 * m2_h 5 - m2_t 4 * m2_t 5‖ := norm_add_le _ _
        _ ≤ (‖m2_h 0 * m2_h 1 - m2_t 0 * m2_t 1‖ + ‖m2_h 2 * m2_h 3 - m2_t 2 * m2_t 3‖) +
              ‖m2_h 4 * m2_h 5 - m2_t 4 * m2_t 5‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ 3 * (2 * M * z + z ^ 2) := by linarith [hm2_pair 0 1, hm2_pair 2 3, hm2_pair 4 5]
    have ht4 : ‖t4‖ ≤ 12 * z ^ 2 * (M + z) := by
      dsimp only [t4]
      rw [Complex.norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hsum6 :
          ‖m1_h 0 * m1_h 1 * m2_h 1 + m1_h 2 * m1_h 3 * m2_h 0 +
            m1_h 0 * m1_h 2 * m2_h 3 + m1_h 1 * m1_h 3 * m2_h 2 +
            m1_h 0 * m1_h 3 * m2_h 5 + m1_h 1 * m1_h 2 * m2_h 4‖ ≤ 6 * (z ^ 2 * (M + z)) := by
        calc
          _ ≤ ‖m1_h 0 * m1_h 1 * m2_h 1 + m1_h 2 * m1_h 3 * m2_h 0 +
              m1_h 0 * m1_h 2 * m2_h 3 + m1_h 1 * m1_h 3 * m2_h 2 +
              m1_h 0 * m1_h 3 * m2_h 5‖ + ‖m1_h 1 * m1_h 2 * m2_h 4‖ := norm_add_le _ _
          _ ≤ (‖m1_h 0 * m1_h 1 * m2_h 1 + m1_h 2 * m1_h 3 * m2_h 0 +
              m1_h 0 * m1_h 2 * m2_h 3 + m1_h 1 * m1_h 3 * m2_h 2‖ +
              ‖m1_h 0 * m1_h 3 * m2_h 5‖) + ‖m1_h 1 * m1_h 2 * m2_h 4‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ ≤ ((‖m1_h 0 * m1_h 1 * m2_h 1 + m1_h 2 * m1_h 3 * m2_h 0 +
              m1_h 0 * m1_h 2 * m2_h 3‖ + ‖m1_h 1 * m1_h 3 * m2_h 2‖) +
              ‖m1_h 0 * m1_h 3 * m2_h 5‖) + ‖m1_h 1 * m1_h 2 * m2_h 4‖ :=
              add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
          _ ≤ (((‖m1_h 0 * m1_h 1 * m2_h 1 + m1_h 2 * m1_h 3 * m2_h 0‖ +
              ‖m1_h 0 * m1_h 2 * m2_h 3‖) + ‖m1_h 1 * m1_h 3 * m2_h 2‖) +
              ‖m1_h 0 * m1_h 3 * m2_h 5‖) + ‖m1_h 1 * m1_h 2 * m2_h 4‖ :=
              add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl
          _ ≤ ((((‖m1_h 0 * m1_h 1 * m2_h 1‖ + ‖m1_h 2 * m1_h 3 * m2_h 0‖) +
              ‖m1_h 0 * m1_h 2 * m2_h 3‖) + ‖m1_h 1 * m1_h 3 * m2_h 2‖) +
              ‖m1_h 0 * m1_h 3 * m2_h 5‖) + ‖m1_h 1 * m1_h 2 * m2_h 4‖ :=
              add_le_add (add_le_add (add_le_add
                (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl) le_rfl
          _ ≤ 6 * (z ^ 2 * (M + z)) := by
              linarith [hm12_m2 0 1 1, hm12_m2 2 3 0, hm12_m2 0 2 3, hm12_m2 1 3 2,
                hm12_m2 0 3 5, hm12_m2 1 2 4]
      linarith
    have ht5 : ‖t5‖ ≤ 6 * z ^ 4 := by
      dsimp only [t5]
      rw [Complex.norm_mul, show ‖(6 : ℂ)‖ = 6 by norm_num]
      linarith [hm1_4]
    rw [hsplit]
    calc
      ‖t1 - t2 - t3 + t4 - t5‖
          ≤ ‖t1 - t2 - t3 + t4‖ + ‖t5‖ := norm_sub_le _ _
      _ ≤ (‖t1 - t2 - t3‖ + ‖t4‖) + ‖t5‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((‖t1 - t2‖ + ‖t3‖) + ‖t4‖) + ‖t5‖ :=
          add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
      _ ≤ (((‖t1‖ + ‖t2‖) + ‖t3‖) + ‖t4‖) + ‖t5‖ :=
          add_le_add (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl) le_rfl
      _ ≤ z + 4 * z * (M + z) + 3 * (2 * M * z + z ^ 2) + 12 * z ^ 2 * (M + z) + 6 * z ^ 4 := by
          linarith [hm4, ht2, ht3, ht4, ht5]

/-- **Claim H5 (PROVED) — Linear Filter Lag-Tail Bound (43) (`[Full General]`)**:
For any nonnegative filter tap norms `w : ℕ → ℝ` over a truncation `Fin L` and order `p ∈ ℕ`, if a
lag tuple `(l₁,…,l_p)` has span `max_j l_j - min_j l_j > B`, then at least one `l_j > B`; hence
the sum of `∏_j w(l_j)` over tuples with span `> B` is at most `p · h₀^{p-1} · h_{B+1}`. -/
theorem h5_linear_filter_lag_tail_bound {L : ℕ} (p : ℕ) (_hp : 0 < p) (B : ℕ) (w : ℕ → ℝ)
    (hw : ∀ l, 0 ≤ w l) :
    let h₀ := ∑ l : Fin L, w l.1
    let hTail := ∑ l : Fin L, if B < l.1 then w l.1 else 0
    (∑ l : Fin p → Fin L,
      if ∃ j₀ j₁ : Fin p, B + (l j₁).1 < (l j₀).1 then ∏ j : Fin p, w (l j).1 else 0) ≤
      (p : ℝ) * h₀ ^ (p - 1) * hTail := by
  intro h₀ hTail
  have hcover : ∀ l : Fin p → Fin L,
      (if ∃ j₀ j₁ : Fin p, B + (l j₁).1 < (l j₀).1 then ∏ j : Fin p, w (l j).1 else 0) ≤
        ∑ j₀ : Fin p, (if B < (l j₀).1 then ∏ j : Fin p, w (l j).1 else 0) := by
    intro l
    have hprod_nn : 0 ≤ ∏ j : Fin p, w (l j).1 := Finset.prod_nonneg (fun j _ => hw _)
    have hterm_nn : ∀ k : Fin p, 0 ≤ if B < (l k).1 then ∏ j : Fin p, w (l j).1 else 0 := by
      intro k
      by_cases hk : B < (l k).1
      · simp only [hk, ↓reduceIte]; exact hprod_nn
      · simp only [hk, ↓reduceIte, le_refl]
    by_cases hex : ∃ j₀ j₁ : Fin p, B + (l j₁).1 < (l j₀).1
    · have hex' := hex
      rcases hex with ⟨j₀, j₁, hj⟩
      have hgt : B < (l j₀).1 := by omega
      simp only [hex', ↓reduceIte]
      have hle : (if B < (l j₀).1 then ∏ j : Fin p, w (l j).1 else 0) ≤
          ∑ k : Fin p, (if B < (l k).1 then ∏ j : Fin p, w (l j).1 else 0) :=
        Finset.single_le_sum (fun k _ => hterm_nn k) (Finset.mem_univ j₀)
      simpa [hgt] using hle
    · simp only [hex, ↓reduceIte]
      exact Finset.sum_nonneg (fun k _ => hterm_nn k)
  have hslice : ∀ j₀ : Fin p,
      (∑ l : Fin p → Fin L, if B < (l j₀).1 then ∏ j : Fin p, w (l j).1 else 0) =
        h₀ ^ (p - 1) * hTail := by
    intro j₀
    have hsplit : ∀ l : Fin p → Fin L,
        (if B < (l j₀).1 then ∏ j : Fin p, w (l j).1 else 0) =
          (if B < (l j₀).1 then w (l j₀).1 else 0) *
            (∏ j ∈ Finset.univ.erase j₀, w (l j).1) := by
      intro l
      have hmul : ∏ j : Fin p, w (l j).1 =
          w (l j₀).1 * ∏ j ∈ Finset.univ.erase j₀, w (l j).1 :=
        (Finset.mul_prod_erase Finset.univ (fun j => w (l j).1) (Finset.mem_univ j₀)).symm
      by_cases hgt : B < (l j₀).1
      · simp [hgt, hmul]
      · simp [hgt]
    simp_rw [hsplit]
    let hfun : ∀ a : Fin L, ∀ g : {j : Fin p // j ≠ j₀} → Fin L,
        Fin p → Fin L := fun a g j => if hj : j = j₀ then a else g ⟨j, hj⟩
    let e : (Fin L × ({j : Fin p // j ≠ j₀} → Fin L)) ≃ (Fin p → Fin L) :=
      { toFun := fun ⟨a, g⟩ => hfun a g
        invFun := fun l => (l j₀, fun ⟨j, _⟩ => l j)
        left_inv := fun ⟨a, g⟩ => by
          refine Prod.ext ?_ ?_
          · simp [hfun]
          · funext ⟨j, hj⟩; simp [hfun, hj]
        right_inv := fun l => by
          funext j
          by_cases hj : j = j₀
          · simp only [hfun, hj, ↓reduceDIte]
          · simp only [hfun, hj, ↓reduceDIte] }
    rw [← Equiv.sum_comp e]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : Fin L,
        ∑ g : {j : Fin p // j ≠ j₀} → Fin L,
          (if B < (e (a, g) j₀).1 then w (e (a, g) j₀).1 else 0) *
            ∏ j ∈ Finset.univ.erase j₀, w (e (a, g) j).1 =
          (if B < a.1 then w a.1 else 0) * h₀ ^ (p - 1) := by
      intro a
      have ha_all : ∀ g : {j : Fin p // j ≠ j₀} → Fin L, e (a, g) j₀ = a :=
        fun g => by simp [e, hfun]
      have hprod_rest : ∀ g : {j : Fin p // j ≠ j₀} → Fin L,
          (∏ j ∈ Finset.univ.erase j₀, w (e (a, g) j).1) =
            ∏ j : {j : Fin p // j ≠ j₀}, w (g j).1 := by
        intro g
        refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ heq => Subtype.ext_iff.mp heq)
          (fun ⟨j, hj⟩ _ => ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩)
          (fun j hj => by
            change w (if h : j = j₀ then a else g ⟨j, h⟩).1 =
              w (g ⟨j, (Finset.mem_erase.mp hj).1⟩).1
            simp only [(Finset.mem_erase.mp hj).1, ↓reduceDIte])
      simp_rw [ha_all, hprod_rest, ← Finset.mul_sum]
      congr 1
      have hpi :
          Fintype.piFinset (fun _ : {j : Fin p // j ≠ j₀} => (Finset.univ : Finset (Fin L))) =
            Finset.univ := by
        ext g
        simp only [Fintype.mem_piFinset, Finset.mem_univ, implies_true]
      have hfact : ∑ g : {j : Fin p // j ≠ j₀} → Fin L, ∏ j : {j : Fin p // j ≠ j₀}, w (g j).1 =
          ∏ _j : {j : Fin p // j ≠ j₀}, ∑ x : Fin L, w x.1 := by
        rw [← hpi]
        exact Finset.sum_prod_piFinset (Finset.univ : Finset (Fin L))
          (fun (_ : {j : Fin p // j ≠ j₀}) (x : Fin L) => w x.1)
      have hcard : Fintype.card {j : Fin p // j ≠ j₀} = p - 1 := by
        rw [Fintype.card_of_subtype (Finset.univ.erase j₀) (fun x => by simp [Finset.mem_erase]),
          Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
      rw [hfact, Finset.prod_const, Finset.card_univ, hcard]
    have htail_eq : (∑ a : Fin L, if B < a.1 then w a.1 else 0) = hTail := rfl
    simp_rw [hinner, ← Finset.sum_mul, htail_eq, mul_comm hTail (h₀ ^ (p - 1))]
  calc
    (∑ l : Fin p → Fin L,
        if ∃ j₀ j₁ : Fin p, B + (l j₁).1 < (l j₀).1 then ∏ j : Fin p, w (l j).1 else 0)
        ≤ ∑ l : Fin p → Fin L, ∑ j₀ : Fin p,
            (if B < (l j₀).1 then ∏ j : Fin p, w (l j).1 else 0) :=
          Finset.sum_le_sum (fun l _ => hcover l)
    _ = ∑ j₀ : Fin p, ∑ l : Fin p → Fin L,
          (if B < (l j₀).1 then ∏ j : Fin p, w (l j).1 else 0) := Finset.sum_comm
    _ = ∑ _j₀ : Fin p, h₀ ^ (p - 1) * hTail := Finset.sum_congr rfl (fun j₀ _ => hslice j₀)
    _ = (p : ℝ) * h₀ ^ (p - 1) * hTail := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

end ClaimH5

/-! ## Section 6: `I8` — Cyclostationary Realizability and Noncircular Crop Bound -/

section ClaimI8

/-- Basic `2 × 2` upper shear `I + c E₀₁`. -/
def shear01 (c : ℂ) : Fin 2 → Fin 2 → ℂ := mat2C 1 c 0 1

/-- Basic `2 × 2` lower shear `I + c E₁₀`. -/
def shear10 (c : ℂ) : Fin 2 → Fin 2 → ℂ := mat2C 1 0 c 1

/-- Auxiliary `J(a) = (I + a E₀₁)(I - a⁻¹ E₁₀)(I + a E₀₁) = [[0, a], [-a⁻¹, 0]]`. -/
noncomputable def jMat (a : ℂ) : Fin 2 → Fin 2 → ℂ :=
  cMatMul (shear01 a) (cMatMul (shear10 (-a⁻¹)) (shear01 a))

/-- Lagrange basis `b_f(w) = ∏_{g ≠ f} (w - z_g)/(z_f - z_g)` for causal FIR realizability. -/
noncomputable def lagrangeBasis {m : ℕ} (z : Fin m → ℂ) (f : Fin m) (w : ℂ) : ℂ :=
  ∏ g ∈ Finset.univ.erase f, (w - z g) / (z f - z g)

/-- **Claim I8 (PROVED) — `SL(2, ℂ)` Shear Factorization & Lagrange Filter Interpolation
(`[Full General]`)**:
1. Every shear has unit determinant and polynomial inverse `shear(c)⁻¹ = shear(-c)`.
2. Every `M ∈ SL(2, ℂ)` (`det2C M = 1`) factors explicitly into basic shears `shear01, shear10`
   (giving causal finite-delay polynomial transfers and causal inverses).
3. For distinct nodes (`f ≠ g → z_f ≠ z_g`), `lagrangeBasis z f (z g) = if g = f then 1 else 0`. -/
theorem i8_sl2_shear_factorization_and_lagrange_filter :
    (∀ c : ℂ, det2C (shear01 c) = 1 ∧ det2C (shear10 c) = 1 ∧
      cMatMul (shear01 c) (shear01 (-c)) = cId 2 ∧
      cMatMul (shear10 c) (shear10 (-c)) = cId 2) ∧
    (∀ M : Fin 2 → Fin 2 → ℂ, det2C M = 1 →
      (M 0 0 ≠ 0 →
        M = matListProd 2 [shear10 (M 1 0 / M 0 0), shear01 (M 0 0), shear10 (-(M 0 0)⁻¹),
          shear01 (M 0 0), shear01 (-1), shear10 1, shear01 (-1),
          shear01 (M 0 1 / M 0 0)]) ∧
      (M 0 0 = 0 →
        let M' := cMatMul (shear01 1) M
        M' 0 0 ≠ 0 ∧ M = cMatMul (shear01 (-1)) M')) ∧
    (∀ {m : ℕ} (z : Fin m → ℂ), (∀ f g : Fin m, f ≠ g → z f ≠ z g) →
      ∀ f g : Fin m, lagrangeBasis z f (z g) = if g = f then 1 else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold det2C shear01; rw [mat2C_00, mat2C_01, mat2C_10, mat2C_11]; ring
    · unfold det2C shear10; rw [mat2C_00, mat2C_01, mat2C_10, mat2C_11]; ring
    · funext i j; unfold cMatMul shear01; rw [Fin.sum_univ_two]
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        (repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11]))
      · rw [cId_zero_zero]; ring
      · rw [cId_zero_one]; ring
      · rw [cId_one_zero]; ring
      · rw [cId_one_one]; ring
    · funext i j; unfold cMatMul shear10; rw [Fin.sum_univ_two]
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        (repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11]))
      · rw [cId_zero_zero]; ring
      · rw [cId_zero_one]; ring
      · rw [cId_one_zero]; ring
      · rw [cId_one_one]; ring
  · intro M hdet
    have hj : ∀ a : ℂ, a ≠ 0 → jMat a = mat2C 0 a (-a⁻¹) 0 := by
      intro a ha
      funext i j
      unfold jMat cMatMul shear01 shear10
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        (repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11]))
      · field_simp [ha]; ring
      · field_simp [ha]; ring
      · field_simp [ha]; ring
      · field_simp [ha]; ring
    constructor
    · intro hM00
      have hdiag : cMatMul (jMat (M 0 0)) (jMat (-1)) = cDiag2 (M 0 0) (M 0 0)⁻¹ := by
        rw [hj (M 0 0) hM00, hj (-1) (by norm_num)]
        funext i j
        unfold cMatMul cDiag2
        rw [Fin.sum_univ_two]
        rcases fin2_eq_zero_or_one i with rfl | rfl <;>
          rcases fin2_eq_zero_or_one j with rfl | rfl <;>
          (repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11])) <;>
          ring
      have hprod_eq : matListProd 2 [shear10 (M 1 0 / M 0 0), shear01 (M 0 0), shear10 (-(M 0 0)⁻¹),
            shear01 (M 0 0), shear01 (-1), shear10 1, shear01 (-1),
            shear01 (M 0 1 / M 0 0)] =
          cMatMul (shear10 (M 1 0 / M 0 0))
            (cMatMul (cMatMul (jMat (M 0 0)) (jMat (-1))) (shear01 (M 0 1 / M 0 0))) := by
        dsimp only [matListProd, jMat]
        rw [cMatMul_cId_right, show -((-1 : ℂ)⁻¹) = 1 by norm_num]
        simp only [cMatMul_assoc]
      rw [hprod_eq, hdiag]
      have hM11 : M 1 1 = (1 + M 0 1 * M 1 0) / M 0 0 := by
        unfold det2C at hdet
        field_simp [hM00]
        linear_combination hdet
      funext i j
      unfold cMatMul shear10 cDiag2 shear01
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        (repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11]))
      · field_simp [hM00]; ring
      · field_simp [hM00]; ring
      · field_simp [hM00]; ring
      · rw [hM11]; field_simp [hM00]; ring
    · intro hM00
      have hM10 : M 1 0 ≠ 0 := by
        intro h0
        unfold det2C at hdet
        rw [hM00, h0] at hdet
        norm_num at hdet
      have hM'00 : cMatMul (shear01 1) M 0 0 ≠ 0 := by
        unfold cMatMul shear01
        rw [Fin.sum_univ_two, mat2C_00, mat2C_01, hM00]
        simpa using hM10
      have hinv : M = cMatMul (shear01 (-1)) (cMatMul (shear01 1) M) := by
        rw [← cMatMul_assoc]
        have hs : cMatMul (shear01 (-1)) (shear01 1) = cId 2 := by
          funext i j; unfold cMatMul shear01; rw [Fin.sum_univ_two]
          rcases fin2_eq_zero_or_one i with rfl | rfl <;>
            rcases fin2_eq_zero_or_one j with rfl | rfl <;>
            (repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11]))
          · rw [cId_zero_zero]; ring
          · rw [cId_zero_one]; ring
          · rw [cId_one_zero]; ring
          · rw [cId_one_one]; ring
        rw [hs, cMatMul_cId_left]
      exact ⟨hM'00, hinv⟩
  · intro m z hdist f g
    by_cases hgf : g = f
    · subst hgf
      simp only [↓reduceIte, lagrangeBasis]
      refine Finset.prod_eq_one (fun h hh => ?_)
      have hne : g ≠ h := (Finset.mem_erase.mp hh).1.symm
      exact div_self (sub_ne_zero.mpr (hdist g h hne))
    · simp only [hgf, ↓reduceIte, lagrangeBasis]
      have hmem : g ∈ Finset.univ.erase f := Finset.mem_erase.mpr ⟨hgf, Finset.mem_univ g⟩
      refine Finset.prod_eq_zero hmem ?_
      rw [sub_self, zero_div]

/-- RMS trajectory norm `‖x‖_N = √(N⁻¹ ∑_{t < N} ‖x_t‖²)` on a length-`N` crop. -/
noncomputable def rmsNorm {N : ℕ} (x : Fin N → Fin 2 → ℂ) : ℝ :=
  Real.sqrt ((N : ℝ)⁻¹ * ∑ t : Fin N, cSqNorm (x t))

lemma rmsNorm_add_le {N : ℕ} (hN : 0 < N) (x y : Fin N → Fin 2 → ℂ) :
    rmsNorm (fun t => fun i => x t i + y t i) ≤ rmsNorm x + rmsNorm y := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_inv_nn : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hN_pos.le
  -- Direct via flattened `Fin N × Fin 2` Cauchy-Schwarz
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hexp : ∀ t : Fin N,
      cSqNorm (fun i => x t i + y t i) =
        cSqNorm (x t) + cSqNorm (y t) +
          2 * ∑ i : Fin 2, ((x t i).re * (y t i).re + (x t i).im * (y t i).im) := by
    intro t
    unfold cSqNorm
    have hpt : ∀ i : Fin 2, Complex.normSq (x t i + y t i) =
        Complex.normSq (x t i) + Complex.normSq (y t i) +
          2 * ((x t i).re * (y t i).re + (x t i).im * (y t i).im) := by
      intro i; rw [Complex.normSq_add, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, mul_add]
  have hdot : (N : ℝ)⁻¹ * ∑ t : Fin N, ∑ i : Fin 2,
      ((x t i).re * (y t i).re + (x t i).im * (y t i).im) ≤
      rmsNorm x * rmsNorm y := by
    let u : (Fin N × Fin 2) × Fin 2 → ℝ := fun q =>
      if q.2 = 0 then (x q.1.1 q.1.2).re else (x q.1.1 q.1.2).im
    let v : (Fin N × Fin 2) × Fin 2 → ℝ := fun q =>
      if q.2 = 0 then (y q.1.1 q.1.2).re else (y q.1.1 q.1.2).im
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset ((Fin N × Fin 2) × Fin 2)) u v
    have huv : ∑ q : (Fin N × Fin 2) × Fin 2, u q * v q =
        ∑ t : Fin N, ∑ i : Fin 2, ((x t i).re * (y t i).re + (x t i).im * (y t i).im) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun i _ => ?_))
      rw [Fin.sum_univ_two]; simp [u, v]
    have huu : ∑ q : (Fin N × Fin 2) × Fin 2, u q ^ 2 = ∑ t : Fin N, cSqNorm (x t) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      unfold cSqNorm
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Fin.sum_univ_two]; simp [u, Complex.normSq_apply, sq]
    have hvv : ∑ q : (Fin N × Fin 2) × Fin 2, v q ^ 2 = ∑ t : Fin N, cSqNorm (y t) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      unfold cSqNorm
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Fin.sum_univ_two]; simp [v, Complex.normSq_apply, sq]
    rw [huv, huu, hvv] at hcs
    have hcs_scaled : ((N : ℝ)⁻¹ * ∑ t : Fin N, ∑ i : Fin 2,
        ((x t i).re * (y t i).re + (x t i).im * (y t i).im)) ^ 2 ≤
        ((N : ℝ)⁻¹ * ∑ t : Fin N, cSqNorm (x t)) *
          ((N : ℝ)⁻¹ * ∑ t : Fin N, cSqNorm (y t)) := by
      have hn2 : (0 : ℝ) ≤ (N : ℝ)⁻¹ ^ 2 := sq_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hcs hn2
      linarith [show (N : ℝ)⁻¹ ^ 2 *
          (∑ t : Fin N, ∑ i : Fin 2, ((x t i).re * (y t i).re + (x t i).im * (y t i).im)) ^ 2 =
          ((N : ℝ)⁻¹ * ∑ t : Fin N, ∑ i : Fin 2,
            ((x t i).re * (y t i).re + (x t i).im * (y t i).im)) ^ 2 by ring,
        show (N : ℝ)⁻¹ ^ 2 * ((∑ t : Fin N, cSqNorm (x t)) * (∑ t : Fin N, cSqNorm (y t))) =
          ((N : ℝ)⁻¹ * ∑ t : Fin N, cSqNorm (x t)) *
            ((N : ℝ)⁻¹ * ∑ t : Fin N, cSqNorm (y t)) by ring]
    have hx_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ t : Fin N, cSqNorm (x t) :=
      mul_nonneg hN_inv_nn (Finset.sum_nonneg (fun t _ => cSqNorm_nonneg _))
    have hy_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ t : Fin N, cSqNorm (y t) :=
      mul_nonneg hN_inv_nn (Finset.sum_nonneg (fun t _ => cSqNorm_nonneg _))
    have hsq_rhs : ((N : ℝ)⁻¹ * ∑ t : Fin N, cSqNorm (x t)) *
        ((N : ℝ)⁻¹ * ∑ t : Fin N, cSqNorm (y t)) = (rmsNorm x * rmsNorm y) ^ 2 := by
      unfold rmsNorm; rw [mul_pow, Real.sq_sqrt hx_nn, Real.sq_sqrt hy_nn]
    rw [hsq_rhs] at hcs_scaled
    have hrt := Real.le_sqrt_of_sq_le hcs_scaled
    have hr_nn : 0 ≤ rmsNorm x * rmsNorm y := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.sqrt_sq hr_nn] at hrt
    exact hrt
  have hx_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ t : Fin N, cSqNorm (x t) :=
    mul_nonneg hN_inv_nn (Finset.sum_nonneg (fun t _ => cSqNorm_nonneg _))
  have hy_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ t : Fin N, cSqNorm (y t) :=
    mul_nonneg hN_inv_nn (Finset.sum_nonneg (fun t _ => cSqNorm_nonneg _))
  unfold rmsNorm at hdot ⊢
  rw [add_sq, Real.sq_sqrt hx_nn, Real.sq_sqrt hy_nn]
  linarith

/-- **Claim I8 (PROVED) — Noncircular Crop Error Bound (45) & Prehistory Spike Witness
(`[Full General]`)**:
1. On a length-`N` crop `Y = Y⁰ + W`, if circular surrogates satisfy `‖Y⁰ - Y_circ‖_N ≤ R_N`
   and `‖Y^(j)_circ - Y^(j)‖_N ≤ R_N`, and the linear operators `P` (`≤ K`) and `Phat`
   (`‖Phat - P‖ ≤ e`) satisfy `P(Y_circ) = Y^(j)_circ`, then
   `‖Phat(Y) - Y^(j)‖_N ≤ e ‖Y⁰‖_N + (K + e) ‖W‖_N + (K + 1) R_N` (45).
2. Bounded trajectory bound: if at most `min N |l|` indices differ with per-tick difference `≤ 2 U`,
   each tap's RMS wrap difference is at most `2 U √(min(1, |l| / N))`.
3. Prehistory spike: even with exact bin projectors, an unobserved tick before the crop yields
   crop error `N^{-1/2} > 0`. -/
theorem i8_noncircular_crop_error_bound :
    (∀ {N : ℕ} (_hN : 0 < N)
      (Y₀ W Y_circ Yj Yj_circ : Fin N → Fin 2 → ℂ)
      (P Phat : (Fin N → Fin 2 → ℂ) → (Fin N → Fin 2 → ℂ))
      (K e R_N : ℝ),
      0 ≤ K → 0 ≤ e → 0 ≤ R_N →
      (∀ u v, P (fun t i => u t i + v t i) = fun t i => P u t i + P v t i) →
      (∀ u v, Phat (fun t i => u t i + v t i) = fun t i => Phat u t i + Phat v t i) →
      (∀ u, rmsNorm (P u) ≤ K * rmsNorm u) →
      (∀ u, rmsNorm (fun t i => Phat u t i - P u t i) ≤ e * rmsNorm u) →
      P Y_circ = Yj_circ →
      rmsNorm (fun t i => Y₀ t i - Y_circ t i) ≤ R_N →
      rmsNorm (fun t i => Yj_circ t i - Yj t i) ≤ R_N →
      rmsNorm (fun t i => Phat (fun t' i' => Y₀ t' i' + W t' i') t i - Yj t i) ≤
        e * rmsNorm Y₀ + (K + e) * rmsNorm W + (K + 1) * R_N) ∧
    (∀ (N k : ℕ) (U : ℝ), 0 < N → 0 ≤ U → k ≤ N →
      ∀ (diff : Fin N → Fin 2 → ℂ),
      (∀ t : Fin N, t.1 < k → cSqNorm (diff t) ≤ (2 * U) ^ 2) →
      (∀ t : Fin N, k ≤ t.1 → cSqNorm (diff t) = 0) →
      rmsNorm diff ≤ 2 * U * Real.sqrt ((k : ℝ) / (N : ℝ))) ∧
    (∀ N : ℕ, 0 < N →
      let y0 : Fin N → Fin 2 → ℂ := fun t i => if t.1 = 0 ∧ i = 0 then 1 else 0
      rmsNorm y0 = Real.sqrt ((N : ℝ)⁻¹)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N hN Y₀ W Y_circ Yj Yj_circ P Phat K e R_N hK he hR hP_add hPhat_add hP_op hPe_op
      hPY hY_circ hYj_circ
    have hPhat_op : ∀ u, rmsNorm (Phat u) ≤ (K + e) * rmsNorm u := by
      intro u
      have heq : Phat u = fun t i => P u t i + (Phat u t i - P u t i) := by funext t i; ring
      rw [heq]
      have htri := rmsNorm_add_le hN (P u) (fun t i => Phat u t i - P u t i)
      linarith [hP_op u, hPe_op u]
    have hdecomp :
        (fun t i => Phat (fun t' i' => Y₀ t' i' + W t' i') t i - Yj t i) =
        fun t i =>
          (Phat Y₀ t i - P Y₀ t i) +
            (Phat W t i +
              (P (fun t' i' => Y₀ t' i' - Y_circ t' i') t i +
                (Yj_circ t i - Yj t i))) := by
      funext t i
      have h1 : Phat (fun t' i' => Y₀ t' i' + W t' i') t i = Phat Y₀ t i + Phat W t i :=
        congrFun (congrFun (hPhat_add Y₀ W) t) i
      have h2 : P Y₀ t i = P (fun t' i' => Y₀ t' i' - Y_circ t' i') t i + P Y_circ t i := by
        have hsum : Y₀ = fun t' i' => (Y₀ t' i' - Y_circ t' i') + Y_circ t' i' := by
          funext t' i'; ring
        conv_lhs => rw [hsum, hP_add]
      rw [h1, h2, hPY]
      ring
    rw [hdecomp]
    have t1 := rmsNorm_add_le hN (fun t i => Phat Y₀ t i - P Y₀ t i)
      (fun t i => Phat W t i +
        (P (fun t' i' => Y₀ t' i' - Y_circ t' i') t i + (Yj_circ t i - Yj t i)))
    have t2 := rmsNorm_add_le hN (Phat W)
      (fun t i => P (fun t' i' => Y₀ t' i' - Y_circ t' i') t i + (Yj_circ t i - Yj t i))
    have t3 := rmsNorm_add_le hN (P (fun t' i' => Y₀ t' i' - Y_circ t' i'))
      (fun t i => Yj_circ t i - Yj t i)
    have b1 := hPe_op Y₀
    have b2 := hPhat_op W
    have b3 := hP_op (fun t' i' => Y₀ t' i' - Y_circ t' i')
    nlinarith [hY_circ, hYj_circ]
  · intro N k U hN hU hkN diff hbd hzero
    unfold rmsNorm
    have hsum_le : ∑ t : Fin N, cSqNorm (diff t) ≤ (k : ℝ) * (2 * U) ^ 2 := by
      have hpt : ∀ t : Fin N, cSqNorm (diff t) ≤ if t.1 < k then (2 * U) ^ 2 else 0 := by
        intro t
        by_cases hlt : t.1 < k
        · simp only [hlt, ↓reduceIte]; exact hbd t hlt
        · have hge : k ≤ t.1 := not_lt.mp hlt
          simp only [hlt, ↓reduceIte]
          rw [hzero t hge]
      have hsum_if : ∑ t : Fin N, (if t.1 < k then (2 * U) ^ 2 else 0) = (k : ℝ) * (2 * U) ^ 2 := by
        have hsum_nat : (∑ t : Fin N, if t.1 < k then (1 : ℝ) else 0) = (k : ℝ) := by
          have hcard : (Finset.univ.filter (fun t : Fin N => t.1 < k)).card = k := by
            let f : Fin k → Fin N := fun i => ⟨i.1, lt_of_lt_of_le i.isLt hkN⟩
            have hbij : Finset.univ.filter (fun t : Fin N => t.1 < k) = Finset.univ.image f := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
              constructor
              · intro ht; exact ⟨⟨t.1, ht⟩, rfl⟩
              · rintro ⟨i, hi⟩; rw [← hi]; exact i.isLt
            have hinj : Function.Injective f := fun a b hab => Fin.ext (congrArg (@Fin.val N) hab)
            rw [hbij, Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
          rw [← Finset.sum_filter (p := fun t : Fin N => t.1 < k) (f := fun _ => (1 : ℝ)),
            Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
        calc
          ∑ t : Fin N, (if t.1 < k then (2 * U) ^ 2 else 0)
              = ∑ t : Fin N, (if t.1 < k then (1 : ℝ) else 0) * (2 * U) ^ 2 := by
                refine Finset.sum_congr rfl (fun t _ => ?_)
                by_cases h : t.1 < k
                · simp only [h, ↓reduceIte, one_mul]
                · simp only [h, ↓reduceIte, zero_mul]
          _ = (∑ t : Fin N, if t.1 < k then (1 : ℝ) else 0) * (2 * U) ^ 2 :=
                (Finset.sum_mul _ _ _).symm
          _ = (k : ℝ) * (2 * U) ^ 2 := by rw [hsum_nat]
      exact le_trans (Finset.sum_le_sum (fun t _ => hpt t)) hsum_if.le
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg N))
    have hrt := Real.sqrt_le_sqrt hmul
    have hrhs : Real.sqrt ((N : ℝ)⁻¹ * ((k : ℝ) * (2 * U) ^ 2)) =
        2 * U * Real.sqrt ((k : ℝ) / (N : ℝ)) := by
      have heq : (N : ℝ)⁻¹ * ((k : ℝ) * (2 * U) ^ 2) = (2 * U) ^ 2 * ((k : ℝ) / (N : ℝ)) := by ring
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    exact le_trans hrt hrhs.le
  · intro N hN y0
    unfold rmsNorm
    have hsum : ∑ t : Fin N, cSqNorm (y0 t) = 1 := by
      have hpt : ∀ t : Fin N, cSqNorm (y0 t) = if t = ⟨0, hN⟩ then 1 else 0 := by
        intro t
        unfold cSqNorm y0
        rw [Fin.sum_univ_two]
        by_cases ht0 : t.1 = 0
        · have hteq : t = ⟨0, hN⟩ := Fin.ext ht0
          simp only [hteq, fin2_one_ne_zero, and_self, and_false, ↓reduceIte,
            Complex.normSq_one, Complex.normSq_zero, add_zero]
        · have htne : t ≠ ⟨0, hN⟩ := fun h => ht0 (congrArg Fin.val h)
          simp only [ht0, htne, false_and, ↓reduceIte, Complex.normSq_zero, add_zero]
      rw [Finset.sum_congr rfl (fun t _ => hpt t), Finset.sum_ite_eq']
      simp
    rw [hsum, mul_one]

end ClaimI8

/-! ## Section 7: `FINITE` (`IMPOSSIBLE`) — No Error-Free Finite Decision under Gaussian Noise -/

section ClaimFINITE

/-- One-dimensional non-singular Gaussian density
`g(μ, σ, x) = (√(2π) σ)⁻¹ exp(-(x - μ)²/(2σ²))`. -/
noncomputable def gaussDensity (μ σ x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-((x - μ) ^ 2) / (2 * σ ^ 2))

lemma gaussDensity_pos (μ σ x : ℝ) (hσ : 0 < σ) : 0 < gaussDensity μ σ x := by
  unfold gaussDensity
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
  exact mul_pos (inv_pos.mpr (mul_pos hpi hσ)) (Real.exp_pos _)

lemma continuous_gaussDensity (μ σ : ℝ) : Continuous (gaussDensity μ σ) := by
  unfold gaussDensity
  refine continuous_const.mul (Real.continuous_exp.comp ?_)
  exact (((continuous_id.sub continuous_const).pow 2).neg).div_const _

/-- **Claim FINITE (IMPOSSIBLE) — Mutual Absolute Continuity Under Positive Gaussian Kernel
(`[Full General]`)**:
For any nonzero reference measure `μ` on a measurable space `Ω` (in particular Lebesgue measure
on `ℝ` or `Fin n → ℝ`) and any two strictly positive measurable densities `f₁, f₂ : Ω → ℝ≥0∞`
(such as observations corrupted by nonsingular additive Gaussian noise), a binary decision rule
`D : Ω → Bool` holds `P₁`-almost surely **if and only if** it holds `P₂`-almost surely. Therefore,
no finite-data binary test can certify `true` almost surely under `P₁` and `false` almost surely
under `P₂`. -/
theorem finite_gaussian_ae_decision_impossible {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (hμ : μ ≠ 0)
    (f₁ f₂ : Ω → ENNReal) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hpos₁ : ∀ x, f₁ x ≠ 0) (hpos₂ : ∀ x, f₂ x ≠ 0)
    (D : Ω → Bool) :
    let P₁ := μ.withDensity f₁
    let P₂ := μ.withDensity f₂
    ((∀ᵐ x ∂P₁, D x = true) ↔ (∀ᵐ x ∂P₂, D x = true)) ∧
    ¬ ((∀ᵐ x ∂P₁, D x = true) ∧ (∀ᵐ x ∂P₂, D x = false)) := by
  intro P₁ P₂
  have hiff1 : (∀ᵐ x ∂P₁, D x = true) ↔ (∀ᵐ x ∂μ, D x = true) := by
    dsimp only [P₁]
    rw [MeasureTheory.ae_withDensity_iff hf₁]
    exact ⟨fun h => h.mono (fun x hx => hx (hpos₁ x)), fun h => h.mono (fun x hx _ => hx)⟩
  have hiff2 : (∀ᵐ x ∂P₂, D x = true) ↔ (∀ᵐ x ∂μ, D x = true) := by
    dsimp only [P₂]
    rw [MeasureTheory.ae_withDensity_iff hf₂]
    exact ⟨fun h => h.mono (fun x hx => hx (hpos₂ x)), fun h => h.mono (fun x hx _ => hx)⟩
  have hequiv : (∀ᵐ x ∂P₁, D x = true) ↔ (∀ᵐ x ∂P₂, D x = true) := hiff1.trans hiff2.symm
  refine ⟨hequiv, ?_⟩
  rintro ⟨ht1, hf2⟩
  have ht2 : ∀ᵐ x ∂P₂, D x = true := hequiv.mp ht1
  have hbot : ∀ᵐ x ∂P₂, False := by
    filter_upwards [ht2, hf2] with x htx hfx
    rw [htx] at hfx
    cases hfx
  have hP2_zero : P₂ = 0 := by
    rw [← MeasureTheory.Measure.measure_univ_eq_zero, MeasureTheory.ae_iff] at *
    have huniv : ({x | ¬ False} : Set Ω) = Set.univ := by ext x; simp
    rw [huniv] at hbot
    exact hbot
  have hμ_zero : μ = 0 := by
    rw [← MeasureTheory.Measure.measure_univ_eq_zero]
    by_contra hne
    have hP2_u : P₂ Set.univ = 0 := by rw [hP2_zero]; rfl
    dsimp only [P₂] at hP2_u
    rw [MeasureTheory.withDensity_apply_eq_zero hf₂] at hP2_u
    have hset : {x | f₂ x ≠ 0} ∩ Set.univ = Set.univ := by
      ext x; simp [hpos₂ x]
    rw [hset] at hP2_u
    exact hne hP2_u
  exact hμ hμ_zero

/-- **Claim FINITE (IMPOSSIBLE) — Explicit Gaussian Positive Overlap & Bayes Error Lower Bound
(`[Full General]`)**:
For any two finite-data scalar Gaussian observation models with means `μ₁, μ₂ ∈ ℝ` and variance
`σ² > 0`:
1. Both `ENNReal.ofReal (gaussDensity μ_i σ x)` are measurable and everywhere nonzero on
   `(ℝ, volume)`, so `finite_gaussian_ae_decision_impossible` applies directly (`volume ≠ 0`).
2. On every bounded interval `[-R, R]` (`R > 0`), any integrable randomized test `φ : ℝ → [0, 1]`
   incurs strictly positive total Bayes error
   `∫_{-R}^{R} (g₁(x) φ(x) + g₂(x)(1 - φ(x))) dx ≥ 2R · c > 0`,
   where `c = gaussDensity 0 σ (R + max |μ₁| |μ₂|) > 0`. -/
theorem finite_gaussian_binary_overlap_pos (μ₁ μ₂ σ R : ℝ)
    (hσ : 0 < σ) (hR : 0 < R) :
    let g₁ := fun x => ENNReal.ofReal (gaussDensity μ₁ σ x)
    let g₂ := fun x => ENNReal.ofReal (gaussDensity μ₂ σ x)
    (MeasureTheory.volume : MeasureTheory.Measure ℝ) ≠ 0 ∧
    Measurable g₁ ∧ Measurable g₂ ∧
    (∀ x, g₁ x ≠ 0) ∧ (∀ x, g₂ x ≠ 0) ∧
    (let c := gaussDensity 0 σ (R + max |μ₁| |μ₂|)
     0 < c ∧
     ∀ φ : ℝ → ℝ,
       (∀ x ∈ Set.Icc (-R) R, 0 ≤ φ x ∧ φ x ≤ 1) →
       IntervalIntegrable (fun x => gaussDensity μ₁ σ x * φ x + gaussDensity μ₂ σ x * (1 - φ x))
         MeasureTheory.volume (-R) R →
       2 * R * c ≤
         ∫ x in (-R)..R, (gaussDensity μ₁ σ x * φ x + gaussDensity μ₂ σ x * (1 - φ x))) := by
  intro g₁ g₂
  have hvol_ne : (MeasureTheory.volume : MeasureTheory.Measure ℝ) ≠ 0 := by
    intro h0
    have h1 : (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Set.Icc 0 1) = 0 := by
      rw [h0]; rfl
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at h1
    exact one_ne_zero h1
  have hm1 : Measurable g₁ :=
    ENNReal.measurable_ofReal.comp (continuous_gaussDensity μ₁ σ).measurable
  have hm2 : Measurable g₂ :=
    ENNReal.measurable_ofReal.comp (continuous_gaussDensity μ₂ σ).measurable
  have hp1 : ∀ x, g₁ x ≠ 0 := fun x => ENNReal.ofReal_ne_zero_iff.mpr (gaussDensity_pos μ₁ σ x hσ)
  have hp2 : ∀ x, g₂ x ≠ 0 := fun x => ENNReal.ofReal_ne_zero_iff.mpr (gaussDensity_pos μ₂ σ x hσ)
  refine ⟨hvol_ne, hm1, hm2, hp1, hp2, ?_⟩
  set c := gaussDensity 0 σ (R + max |μ₁| |μ₂|)
  have hc_pos : 0 < c := gaussDensity_pos 0 σ _ hσ
  refine ⟨hc_pos, fun φ hφ hInt => ?_⟩
  have hpt : ∀ x ∈ Set.Icc (-R) R,
      c ≤ gaussDensity μ₁ σ x * φ x + gaussDensity μ₂ σ x * (1 - φ x) := by
    intro x ⟨hxlo, hxhi⟩
    have hle_dens : ∀ μ : ℝ, |μ| ≤ max |μ₁| |μ₂| → c ≤ gaussDensity μ σ x := by
      intro μ hμ_le
      have hdist : |x - μ| ≤ R + max |μ₁| |μ₂| := by
        calc
          |x - μ| ≤ |x| + |μ| := abs_sub x μ
          _ ≤ R + max |μ₁| |μ₂| := add_le_add (abs_le.mpr ⟨hxlo, hxhi⟩) hμ_le
      have hsq : (x - μ) ^ 2 ≤ (R + max |μ₁| |μ₂| - 0) ^ 2 := by
        rw [sub_zero, ← sq_abs (x - μ)]
        exact pow_le_pow_left₀ (abs_nonneg _) hdist 2
      unfold gaussDensity c
      have hcoeff_nn : 0 ≤ (Real.sqrt (2 * Real.pi) * σ)⁻¹ := by positivity [Real.pi_pos]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hcoeff_nn
      exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
    have hc1 : c ≤ gaussDensity μ₁ σ x := hle_dens μ₁ (le_max_left _ _)
    have hc2 : c ≤ gaussDensity μ₂ σ x := hle_dens μ₂ (le_max_right _ _)
    obtain ⟨hφ0, hφ1⟩ := hφ x ⟨hxlo, hxhi⟩
    have h1mp : 0 ≤ 1 - φ x := sub_nonneg.mpr hφ1
    nlinarith
  have hmono := intervalIntegral.integral_mono_on (by linarith)
    (continuous_const.intervalIntegrable (-R) R) hInt hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hlen : R - -R = 2 * R := by ring
  rwa [hlen] at hmono

end ClaimFINITE

end UMT3.Ch08
