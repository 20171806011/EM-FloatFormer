import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Universal Mathematical Toolkit — Pillar 1: Non-Commutative Quadratic Flux & Trajectory Attribution

Machine-checked Lean 4.36.0 + Mathlib4 formalization of the general operator-theoretic engine
for arbitrary non-commutative time-varying linear state-space recursions:
$$S_{t+1} = S_t A_t + B_t.$$

## Main Theorems (Zero `sorry`, Standard Axioms Only)
1. `quadratic_flux_step`: Single-step generalized metric dissipation identity
   `P * (M - A * M * Aᵀ) * Pᵀ = P * M * Pᵀ - (P * A) * M * (P * A)ᵀ`.
2. `quadratic_flux_telescope`: Exact multi-step non-commutative right-product telescoping identity
   `∑ k ∈ range K, P(k) * (M - A(k) * M * A(k)ᵀ) * P(k)ᵀ = M - P(K) * M * P(K)ᵀ`.
3. `generalized_erase_dissipation` & `generalized_erase_nonexpansive`: Exact Hilbert-space energy
   decomposition `‖x‖² - ‖α(x - β⟨x, k⟩k)‖² = (1 - α²)‖x‖² + α²β(2 - β)⟨x, k⟩² ≥ 0`.
4. `exact_trajectory_perturbation_telescope`: Exact finite-difference counterfactual attribution
   across any horizon `K` without Taylor truncation error:
   `S̄(K) - S(K) = (S̄(0) - S(0)) * Φ̄(0, K) + ∑ k ∈ range K, (S(k)*(Ā(k) - A(k)) + (B̄(k) - B(k))) * Φ̄(k+1, K)`.
5. `window_contraction_geometric_decay`: Uniform window dissipation `E((q+1)N) ≤ (1 - δ) E(qN)`
   plus non-expansive remainders implies geometric stability `E(qN + r) ≤ (1 - δ)^q E(0)` for all `q, r`.
-/

namespace UniversalToolkit.QuadraticFlux

open scoped BigOperators Matrix

section MatrixFlux

variable {m n : Type*} [Fintype n] [DecidableEq n]

/-- Ordered right-multiplied state-transition product `P(0) = 1`, `P(k + 1) = P(k) * A(k)`. -/
def rightPrefix (A : ℕ → Matrix n n ℝ) : ℕ → Matrix n n ℝ
  | 0 => 1
  | k + 1 => rightPrefix A k * A k

/-- Ordered right-multiplied suffix product over `[k, K)`:
`rightSuffix A k K = A(k) * A(k+1) * ... * A(K-1)` when `k ≤ K`. -/
def rightSuffix (A : ℕ → Matrix n n ℝ) (k : ℕ) : ℕ → Matrix n n ℝ
  | 0 => 1
  | K + 1 =>
    if k ≤ K then rightSuffix A k K * A K else 1

/-- Local one-step generalized metric dissipation matrix `M - A * M * Aᵀ`. -/
def stepDissipation (M A : Matrix n n ℝ) : Matrix n n ℝ :=
  M - A * M * Aᵀ

omit [DecidableEq n] in
/-- **Theorem 1.1 (`quadratic_flux_step`)**:
Transporting the local dissipation `M - A * M * Aᵀ` by any prefix matrix `P` yields the exact
consecutive Gramian difference `P * M * Pᵀ - (P * A) * M * (P * A)ᵀ`. -/
theorem quadratic_flux_step (P M A : Matrix n n ℝ) :
    P * stepDissipation M A * Pᵀ = P * M * Pᵀ - (P * A) * M * (P * A)ᵀ := by
  unfold stepDissipation
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- **Theorem 1.2 (`quadratic_flux_telescope`)**:
For **any** non-commutative sequence `A : ℕ → Matrix n n ℝ` and **any** metric matrix `M`,
the sum of transported local dissipations over `[0, K)` equals `M - P(K) * M * P(K)ᵀ` identically. -/
theorem quadratic_flux_telescope (M : Matrix n n ℝ) (A : ℕ → Matrix n n ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range K,
      rightPrefix A k * stepDissipation M (A k) * (rightPrefix A k)ᵀ) =
    M - rightPrefix A K * M * (rightPrefix A K)ᵀ := by
  induction K with
  | zero =>
    simp [rightPrefix]
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, quadratic_flux_step]
    simp only [rightPrefix]
    abel

/-- State evolution `S(k + 1) = S(k) * A(k) + B(k)` from initial state `S0`. -/
def evolveState (S0 : Matrix m n ℝ) (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix m n ℝ) :
    ℕ → Matrix m n ℝ
  | 0 => S0
  | k + 1 => evolveState S0 A B k * A k + B k

lemma rightSuffix_self (A : ℕ → Matrix n n ℝ) (K : ℕ) :
    rightSuffix A K K = 1 := by
  cases K with
  | zero => rfl
  | succ K =>
    simp [rightSuffix]

lemma rightSuffix_step (A : ℕ → Matrix n n ℝ) {k K : ℕ} (hk : k ≤ K) :
    rightSuffix A k (K + 1) = rightSuffix A k K * A K := by
  simp [rightSuffix, hk]

/-- **Theorem 1.3 (`exact_trajectory_perturbation_telescope`)**:
Exact zero-truncation-error counterfactual attribution between any baseline recursion `(S0, A, B)`
and any perturbed recursion `(S̄0, Ā, B̄)` across an arbitrary horizon `K`. -/
theorem exact_trajectory_perturbation_telescope
    (S0 S0_bar : Matrix m n ℝ)
    (A A_bar : ℕ → Matrix n n ℝ)
    (B B_bar : ℕ → Matrix m n ℝ) (K : ℕ) :
    evolveState S0_bar A_bar B_bar K - evolveState S0 A B K =
      (S0_bar - S0) * rightSuffix A_bar 0 K +
      ∑ k ∈ Finset.range K,
        (evolveState S0 A B k * (A_bar k - A k) + (B_bar k - B k)) *
          rightSuffix A_bar (k + 1) K := by
  induction K with
  | zero =>
    simp [evolveState, rightSuffix]
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hself : rightSuffix A_bar (K + 1) (K + 1) = 1 := rightSuffix_self A_bar (K + 1)
    rw [hself, Matrix.mul_one]
    have h0 : rightSuffix A_bar 0 (K + 1) = rightSuffix A_bar 0 K * A_bar K :=
      rightSuffix_step A_bar (Nat.zero_le K)
    rw [h0]
    have hsum :
        (∑ k ∈ Finset.range K,
          (evolveState S0 A B k * (A_bar k - A k) + (B_bar k - B k)) *
            rightSuffix A_bar (k + 1) (K + 1)) =
        (∑ k ∈ Finset.range K,
          (evolveState S0 A B k * (A_bar k - A k) + (B_bar k - B k)) *
            rightSuffix A_bar (k + 1) K) * A_bar K := by
      have hmat_sum_mul : ∀ (N : ℕ) (F : ℕ → Matrix m n ℝ) (R : Matrix n n ℝ),
          (∑ k ∈ Finset.range N, F k) * R = ∑ k ∈ Finset.range N, F k * R := by
        intro N F R
        induction N with
        | zero => simp
        | succ N ihN =>
          rw [Finset.sum_range_succ, Matrix.add_mul, ihN, Finset.sum_range_succ]
      rw [hmat_sum_mul]
      refine Finset.sum_congr rfl ?_
      intro k hk
      have hk_lt : k < K := Finset.mem_range.mp hk
      have hk1 : k + 1 ≤ K := Nat.succ_le_of_lt hk_lt
      rw [rightSuffix_step A_bar hk1, Matrix.mul_assoc]
    rw [hsum]
    simp only [evolveState]
    have hstep :
        (evolveState S0_bar A_bar B_bar K * A_bar K + B_bar K) -
          (evolveState S0 A B K * A K + B K) =
        (evolveState S0_bar A_bar B_bar K - evolveState S0 A B K) * A_bar K +
          (evolveState S0 A B K * (A_bar K - A K) + (B_bar K - B K)) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [hstep, ih, Matrix.add_mul, Matrix.mul_assoc]
    abel

end MatrixFlux

section HilbertErase

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Generalized gated Householder / DeltaNet step `T(x) = α • (x - (β * ⟨x, k⟩) • k)`. -/
noncomputable def gatedErase (α β : ℝ) (k x : E) : E :=
  α • (x - (β * inner ℝ x k) • k)

/-- **Theorem 1.4 (`generalized_erase_dissipation`)**:
Exact Hilbert-space norm-squared dissipation identity for arbitrary decay `α` and step size `β`. -/
theorem generalized_erase_dissipation (α β : ℝ) (k x : E) (hk : ‖k‖ = 1) :
    ‖x‖ ^ 2 - ‖gatedErase α β k x‖ ^ 2 =
      (1 - α ^ 2) * ‖x‖ ^ 2 + α ^ 2 * β * (2 - β) * (inner ℝ x k) ^ 2 := by
  have h1 : ‖x - (β * inner ℝ x k) • k‖ ^ 2 =
      ‖x‖ ^ 2 - β * (2 - β) * (inner ℝ x k) ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hk, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  unfold gatedErase
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, h1]
  ring

/-- **Theorem 1.5 (`generalized_erase_nonexpansive`)**:
Whenever `α² ≤ 1` and `0 ≤ β ≤ 2`, the gated rank-1 erase operator is strictly non-expansive. -/
theorem generalized_erase_nonexpansive (α β : ℝ) (k x : E) (hk : ‖k‖ = 1)
    (hα : α ^ 2 ≤ 1) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) :
    ‖gatedErase α β k x‖ ≤ ‖x‖ := by
  have hd := generalized_erase_dissipation α β k x hk
  have ht1 : 0 ≤ (1 - α ^ 2) * ‖x‖ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hα) (sq_nonneg ‖x‖)
  have ht2 : 0 ≤ α ^ 2 * β * (2 - β) * (inner ℝ x k) ^ 2 := by
    have hα2 : 0 ≤ α ^ 2 := sq_nonneg α
    have h2β : 0 ≤ 2 - β := sub_nonneg.mpr hβ2
    positivity
  have hsq : ‖gatedErase α β k x‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith
  nlinarith [norm_nonneg x, norm_nonneg (gatedErase α β k x)]

end HilbertErase

section WindowStability

/-- **Theorem 1.6 (`window_contraction_geometric_decay`)**:
If a non-negative energy sequence `E : ℕ → ℝ` is non-increasing step-by-step (`E(t+1) ≤ E(t)`)
and every window of length `N` contracts energy by at least `δ ∈ [0, 1]`
(`E(t + N) ≤ (1 - δ) * E(t)`), then `E(q * N + r) ≤ (1 - δ)^q * E(0)` for all `q, r : ℕ`. -/
theorem window_contraction_geometric_decay
    (E : ℕ → ℝ) (N : ℕ) (δ : ℝ)
    (hδ1 : δ ≤ 1)
    (hmono : ∀ t : ℕ, E (t + 1) ≤ E t)
    (hwin : ∀ t : ℕ, E (t + N) ≤ (1 - δ) * E t) :
    ∀ q r : ℕ, E (q * N + r) ≤ (1 - δ) ^ q * E 0 := by
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  have hmono_add : ∀ a r : ℕ, E (a + r) ≤ E a := by
    intro a r
    induction r with
    | zero => simp
    | succ r ihr =>
      calc
        E (a + (r + 1)) = E ((a + r) + 1) := by ring_nf
        _ ≤ E (a + r) := hmono (a + r)
        _ ≤ E a := ihr
  intro q
  induction q with
  | zero =>
    intro r
    simpa using hmono_add 0 r
  | succ q ih =>
    intro r
    have hstep1 : E ((q + 1) * N + r) ≤ E ((q + 1) * N) :=
      hmono_add ((q + 1) * N) r
    have hrew : (q + 1) * N = q * N + N := by ring
    have hstep2 : E (q * N + N) ≤ (1 - δ) * E (q * N) := hwin (q * N)
    have hstep3 : E (q * N) ≤ (1 - δ) ^ q * E 0 := by
      simpa using ih 0
    have hstep4 : (1 - δ) * E (q * N) ≤ (1 - δ) * ((1 - δ) ^ q * E 0) :=
      mul_le_mul_of_nonneg_left hstep3 h1δ
    calc
      E ((q + 1) * N + r) ≤ E ((q + 1) * N) := hstep1
      _ = E (q * N + N) := by rw [hrew]
      _ ≤ (1 - δ) * E (q * N) := hstep2
      _ ≤ (1 - δ) * ((1 - δ) ^ q * E 0) := hstep4
      _ = (1 - δ) ^ (q + 1) * E 0 := by rw [pow_succ']; ring

end WindowStability

#print axioms quadratic_flux_step
#print axioms quadratic_flux_telescope
#print axioms exact_trajectory_perturbation_telescope
#print axioms generalized_erase_dissipation
#print axioms generalized_erase_nonexpansive
#print axioms window_contraction_geometric_decay

end UniversalToolkit.QuadraticFlux
