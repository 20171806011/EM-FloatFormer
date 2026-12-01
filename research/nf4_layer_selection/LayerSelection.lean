import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! Algebraic kernels for frozen rounding, hard gating, and split selection. -/
namespace LayerSelection

open scoped BigOperators

/-- The centered jitter adds its variance around the *rounded* operator. -/
theorem rounded_second_moment {Ω : Type*} [Fintype Ω] (μ e : Ω → ℝ)
    (f δ v : ℝ) (hμ : ∑ k, μ k = 1) (he : ∑ k, μ k * e k = 0)
    (hv : ∑ k, μ k * e k ^ 2 = v) :
    ∑ k, μ k * (f + δ + e k) ^ 2 = (f + δ) ^ 2 + v := by
  calc
    _ = ∑ k, ((f + δ) ^ 2 * μ k + (2 * (f + δ)) * (μ k * e k) + μ k * e k ^ 2) := by
      apply Finset.sum_congr rfl; intro k _; ring
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hμ, he, hv]; ring

/-- A pre-projection gain with a right inverse can be absorbed into the adapter. -/
theorem compensate_preprojection {ι κ ν : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix κ ι ℝ) (A C : Matrix ι ι ℝ) (B : Matrix ι ν ℝ) (h : A * C = 1) :
    (D * A) * (C * B) = D * B := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, h, Matrix.one_mul]

/-- The same row cannot implement a nonzero target at two different fixed gains. -/
theorem incompatible_shared_row {X : Type*} (a b : ℝ) (h : a ≠ b)
    (target : X → ℝ) (ht : ∃ x, target x ≠ 0) :
    ¬ ∃ row : X → ℝ, (∀ x, a * row x = target x) ∧ (∀ x, b * row x = target x) := by
  rintro ⟨row, ha, hb⟩
  obtain ⟨x, hx⟩ := ht
  have hz : (a - b) * row x = 0 := by rw [sub_mul, ha, hb, sub_self]
  have hr := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h)
  exact hx (by simpa [hr] using (ha x).symm)

/-- Project from the first axis onto a tilted unit ray and back, repeatedly.
The first coordinate of that ray is `a`; it contributes twice each cycle. -/
theorem coherent_cycles (a x : ℝ) (m : ℕ) :
    (fun t : ℝ => (t * a) * a)^[m] x = x * (a ^ 2) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', ih, pow_succ]; ring

section Quadratic
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Complete a general quadratic form at a solution of the normal equation. -/
theorem quadratic_risk_square (K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (c : E →ₗ[ℝ] ℝ)
    (u z : E) (t : ℝ) (hs : ∀ x y, K x y = K y x) (hu : ∀ x, K u x = c x) :
    t - 2 * c z + K z z = t - c u + K (z - u) (z - u) := by
  simp only [map_sub, LinearMap.sub_apply, hs z u, hu]
  ring

/-- A positive semidefinite normal equation gives a global gain upper bound,
including a singular covariance when a solution exists. -/
theorem fitted_gain_le_oracle (K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (c : E →ₗ[ℝ] ℝ) (u z : E)
    (hs : ∀ x y, K x y = K y x) (hu : ∀ x, K u x = c x) (hp : ∀ x, 0 ≤ K x x) :
    2 * c z - K z z ≤ c u := by
  linarith [quadratic_risk_square K c u z 0 hs hu, hp (z - u)]
end Quadratic

noncomputable def early (v q N : ℝ) : ℝ :=
  (1 / (1 + v + 2 * N) + q / ((1 + v) * q + 2 * N)) / 2

noncomputable def late (N : ℝ) : ℝ := 1 / (2 * (1 + N))

noncomputable def margin (v q N : ℝ) : ℝ :=
  q * (1 + 2 * N + 2 * N ^ 2 - v ^ 2) - 2 * N * (N + v)

/-- The signed advantage holds even when the rounded word has zero gain. -/
theorem exact_advantage (v q N : ℝ) (hv : 0 ≤ v) (hq : 0 ≤ q) (hN : 0 < N) :
    early v q N - late N = margin v q N /
      (2 * (1 + N) * (1 + v + 2 * N) * ((1 + v) * q + 2 * N)) := by
  have h₁ : 0 < 1 + N := by positivity
  have h₂ : 0 < 1 + v + 2 * N := by positivity
  have h₃ : 0 < (1 + v) * q + 2 * N := by positivity
  unfold early late margin
  field_simp
  ring

theorem shifted_switch (v q N : ℝ) (hv : 0 ≤ v) (hq : 0 ≤ q) (hN : 0 < N) :
    late N < early v q N ↔ 2 * N * (N + v) < q * (1 + 2 * N + 2 * N ^ 2 - v ^ 2) := by
  rw [← sub_pos, exact_advantage v q N hv hq hN, div_pos_iff_of_pos_right (by positivity)]
  exact sub_pos

theorem zero_jitter_switch (q N : ℝ) (hq : 0 ≤ q) (hN : 0 < N) :
    late N < early 0 q N ↔ 2 * N ^ 2 / (1 + 2 * N + 2 * N ^ 2) < q := by
  rw [shifted_switch 0 q N (by norm_num) hq hN, div_lt_iff₀ (by positivity)]
  ring_nf

theorem bias_loses_at_white_threshold (q N : ℝ) (hq : 0 ≤ q) (hb : q < 1) (hN : 0 < N) :
    early 1 q N < late N := by
  rw [← sub_neg, exact_advantage 1 q N (by norm_num) hq hN]
  apply div_neg_of_neg_of_pos _ (by positivity)
  unfold margin
  nlinarith [mul_pos (sub_pos.mpr hb) (show 0 < 2 * N * (1 + N) by positivity)]

/-- A complete hidden state, including caches, evolves via a deterministic
transition with additive input. This models a gate on the adapter increment. -/
def trajectory {S U : Type*} [Zero U] (step : ℕ → S → U → S) (init : S)
    (gate : ℕ → Bool) (incr : ℕ → U) : ℕ → S
  | 0 => init
  | n + 1 => step n (trajectory step init gate incr n) (if gate n then incr n else 0)

theorem pure_text_trajectory {S U : Type*} [Zero U] (step : ℕ → S → U → S) (init : S)
    (gate : ℕ → Bool) (incr : ℕ → U) (hg : ∀ n, gate n = false) (n : ℕ) :
    trajectory step init gate incr n = trajectory step init gate (fun _ => 0) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [trajectory, hg n, ih]

/-- Finite sequence-space KL vanishes on equal joint laws, including zero masses. -/
theorem equal_sequence_KL {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) (h : ∀ x, p x = q x) :
    ∑ x, p x * Real.log (p x / q x) = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : p x = 0
  · simp [hx]
  · simp [← h x, hx]

section Inflation
variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [Fintype Ω]

/-- The diagonal sum of the frame projection is the number of orthonormal
columns. Only the unit-column part of orthonormality is needed for the trace. -/
theorem frame_projection_trace (U : Matrix ι κ ℝ) (hn : ∀ j, ∑ i, U i j ^ 2 = 1) :
    ∑ i, (U * U.transpose) i i = (Fintype.card κ : ℝ) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  rw [Finset.sum_comm]
  simp [hn]

theorem frame_projection_idempotent [DecidableEq κ] (U : Matrix ι κ ℝ)
    (ho : U.transpose * U = 1) :
    (U * U.transpose) * (U * U.transpose) = U * U.transpose := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc U.transpose, ho, Matrix.one_mul]

/-- The projected space is parametrized uniquely by `κ` linear coordinates.
Together with the diagonal sum this identifies the trace with its dimension. -/
theorem frame_projection_coordinates [DecidableEq κ] (U : Matrix ι κ ℝ)
    (ho : U.transpose * U = 1) :
    Function.Injective U.mulVec ∧ Set.range (U * U.transpose).mulVec = Set.range U.mulVec := by
  have hleft (x : κ → ℝ) : U.transpose.mulVec (U.mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, ho, Matrix.one_mulVec]
  constructor
  · intro x y hxy
    simpa only [hleft] using congrArg U.transpose.mulVec hxy
  · ext y
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨U.transpose.mulVec v, Matrix.mulVec_mulVec v U U.transpose⟩
    · rintro ⟨v, rfl⟩
      exact ⟨U.mulVec v, by rw [← Matrix.mulVec_mulVec, hleft]⟩

/-- Conditional on a feature design, the isotropic target covariance contracts
with its projection to variance times trace. A finite law suffices for the kernel. -/
theorem isotropic_projection_mean [DecidableEq ι] (μ : Ω → ℝ) (y : Ω → ι → ℝ)
    (P : Matrix ι ι ℝ) (s : ℝ)
    (hm : ∀ i j, ∑ k, μ k * (y k i * y k j) = if i = j then s else 0) :
    ∑ k, μ k * (∑ i, ∑ j, P i j * (y k i * y k j)) = s * ∑ i, P i i := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, P i j * ∑ k, μ k * (y k i * y k j) := by
      simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro k _; ring
    _ = _ := by simp [hm, mul_ite, mul_comm]
end Inflation

/-- On the evaluation fold the fitted prediction is fixed. Averaging actual
quadratic risk improvements gives exactly twice its target covariance minus
its second moment. Applied pointwise in the training fold, this is unbiasedness. -/
theorem split_expectation {Ω : Type*} [Fintype Ω] (μ t pred : Ω → ℝ) :
    ∑ k, μ k * (t k ^ 2 - (t k - pred k) ^ 2) =
      2 * (∑ k, μ k * (t k * pred k)) - ∑ k, μ k * pred k ^ 2 := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro k _; ring

theorem null_split_nonpositive {Ω : Type*} [Fintype Ω] (μ t pred : Ω → ℝ)
    (hμ : ∀ k, 0 ≤ μ k) (hc : ∑ k, μ k * (t k * pred k) = 0) :
    ∑ k, μ k * (t k ^ 2 - (t k - pred k) ^ 2) ≤ 0 := by
  rw [split_expectation, hc, mul_zero, zero_sub, neg_nonpos]
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (hμ k) (sq_nonneg _))

/-- The finite-family argument is deterministic once a uniform concentration
event holds. It only needs the comparison of the selected site with the oracle. -/
theorem argmax_regret {I : Type*} (G score : I → ℝ) (best picked : I) (ε : ℝ)
    (herr : ∀ i, |score i - G i| ≤ ε) (hsel : score best ≤ score picked) :
    G best - G picked ≤ 2 * ε := by
  linarith [(abs_le.mp (herr best)).1, (abs_le.mp (herr picked)).2]

/-- Oracle regret pays the fitting gap at the oracle site and two deviations. -/
theorem oracle_regret {I : Type*} (G fitted score : I → ℝ) (best picked : I) (ε : ℝ)
    (herr : ∀ i, |score i - fitted i| ≤ ε) (hsel : score best ≤ score picked)
    (hfit : fitted picked ≤ G picked) :
    G best - G picked ≤ (G best - fitted best) + 2 * ε := by
  linarith [argmax_regret fitted score best picked ε herr hsel]

end LayerSelection

#print axioms LayerSelection.rounded_second_moment
#print axioms LayerSelection.compensate_preprojection
#print axioms LayerSelection.incompatible_shared_row
#print axioms LayerSelection.coherent_cycles
#print axioms LayerSelection.quadratic_risk_square
#print axioms LayerSelection.fitted_gain_le_oracle
#print axioms LayerSelection.exact_advantage
#print axioms LayerSelection.shifted_switch
#print axioms LayerSelection.zero_jitter_switch
#print axioms LayerSelection.bias_loses_at_white_threshold
#print axioms LayerSelection.pure_text_trajectory
#print axioms LayerSelection.equal_sequence_KL
#print axioms LayerSelection.frame_projection_trace
#print axioms LayerSelection.frame_projection_idempotent
#print axioms LayerSelection.frame_projection_coordinates
#print axioms LayerSelection.isotropic_projection_mean
#print axioms LayerSelection.split_expectation
#print axioms LayerSelection.null_split_nonpositive
#print axioms LayerSelection.argmax_regret
#print axioms LayerSelection.oracle_regret
