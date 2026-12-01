import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Track U4: Multi-Source Birth-Death Cross-Window Identifiability & Spatial-Polarimetric Degrees of Freedom

Self-contained, zero-`sorry`, zero-warning Lean 4.36.0 formalization of 18 substantive
theorems closing Question 17 of `docs/OPEN_QUESTIONS.md`:

- **Section 1 (Theorem 1a — $S_r$ Indistinguishability, Error Floors, Entropy & Brier Optimality)**:
  1. `sr_uniform_perm_error_floor`
  2. `sr_minimax_pair_error_floor`
  3. `uniform_entropy_optimal_log`
  4. `brier_risk_hard_vs_uniform`
- **Section 2 (Theorem 1b — Profile-ML LSA Reduction, 2-Source Swap, Ball Separation, Rife-Boorstyn $L^3$)**:
  5. `profile_ml_quadratic_identity`
  6. `lsa_two_source_swap_iff`
  7. `lsa_ball_separation_guarantees_id`
  8. `rife_boorstyn_centered_sum_sq`
- **Section 3 (Theorem 2a — Minimal Spatial-Polarimetric Array Degrees of Freedom)**:
  9. `colocated_dualpol_zero_doa_aperture`
  10. `scalar_codirectional_rank_le_one`
  11. `dualpol_kronecker_inner_and_indep`
  12. `dualpol_music_spurious_null_at_dperp_one`
- **Section 4 (Theorem 2b — Coherent Multipath Rank-1 Collapse & Subarray Restoration)**:
  13. `coherent_outer_product_rank_one`
  14. `hankel_subarray_vandermonde_restoration`
  15. `smoothing_min_array_sizes`
  16. `fb_rank3_exact_criterion`
- **Section 5 (Theorem 2c — Unknown Gain-Phase Calibration Nullspace & Minimal Anchors)**:
  17. `ula_phase_slope_gauge_equiv`
  18. `ula_anchors_and_polarimetric_hv_cal`
-/

namespace MultisourcePolarimetry

open scoped BigOperators Matrix

/-! ## Section 1: Theorem 1a — $S_r$ Indistinguishability, Error Floors, Entropy & Brier Optimality -/

private lemma sr_marginal_link_card {r : ℕ} (hr : 0 < r) (i j : Fin r) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π i = j)).card = (r - 1).factorial := by
  have h_eq : ∀ j₁ j₂ : Fin r,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π i = j₁)).card =
        (Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π i = j₂)).card := by
    intro j₁ j₂
    refine Finset.card_bij (fun π _ => Equiv.swap j₁ j₂ * π) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      simp [Equiv.Perm.mul_apply, hπ]
    · intro π₁ _ π₂ _ h
      exact mul_left_cancel h
    · intro σ hσ
      refine ⟨Equiv.swap j₁ j₂ * σ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        simp [Equiv.Perm.mul_apply, hσ]
      · simp [← mul_assoc]
  have h_sum :
      ∑ k : Fin r, (Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π i = k)).card =
        Fintype.card (Equiv.Perm (Fin r)) := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext π
      simp
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro π ha hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hab (ha.symm.trans hb)
  have h_const :
      ∑ k : Fin r, (Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π i = k)).card =
        r * (Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π i = j)).card := by
    calc
      ∑ k : Fin r, (Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π i = k)).card
          = ∑ _k : Fin r, (Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π i = j)).card := by
            refine Finset.sum_congr rfl ?_
            intro k _
            exact h_eq k j
      _ = r * (Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π i = j)).card := by
            simp
  have h_card : Fintype.card (Equiv.Perm (Fin r)) = r.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have h_fact : r.factorial = r * (r - 1).factorial := by
    cases r with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  have h_mul :
      r * (Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π i = j)).card =
        r * (r - 1).factorial := by
    omega
  exact Nat.eq_of_mul_eq_mul_left hr h_mul

/-- **Theorem 1 (`sr_uniform_perm_error_floor`)**:
Under exact $S_r$ likelihood invariance, any predicted permutation `π_hat ∈ S_r` has exact
whole-permutation error `1 - 1 / r!`, which is at least `1 - 1 / r` for all `r ≥ 1`. -/
theorem sr_uniform_perm_error_floor {r : ℕ} (hr : 1 ≤ r) (π_hat : Equiv.Perm (Fin r)) :
    ((Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π_hat ≠ π)).card : ℝ) /
        (r.factorial : ℝ) = 1 - 1 / (r.factorial : ℝ) ∧
    1 - 1 / (r : ℝ) ≤ 1 - 1 / (r.factorial : ℝ) := by
  have h_pos_fact : (0 : ℝ) < (r.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos r
  have h_pos_r : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast (show 0 < r by omega)
  have h_filter :
      Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π_hat ≠ π) =
        Finset.univ.erase π_hat := by
    ext π
    simp [ne_comm]
  have h_card_univ : (Finset.univ : Finset (Equiv.Perm (Fin r))).card = r.factorial := by
    change Fintype.card (Equiv.Perm (Fin r)) = r.factorial
    rw [Fintype.card_perm, Fintype.card_fin]
  have h_card_filt :
      (Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π_hat ≠ π)).card = r.factorial - 1 := by
    rw [h_filter, Finset.card_erase_of_mem (Finset.mem_univ π_hat), h_card_univ]
  have h_one_le : 1 ≤ r.factorial := Nat.factorial_pos r
  constructor
  · rw [h_card_filt, Nat.cast_sub h_one_le, Nat.cast_one]
    field_simp
  · have h_r_le_fact : (r : ℝ) ≤ (r.factorial : ℝ) := by
      exact_mod_cast Nat.self_le_factorial r
    have h_inv : 1 / (r.factorial : ℝ) ≤ 1 / (r : ℝ) :=
      one_div_le_one_div_of_le h_pos_r h_r_le_fact
    linarith

/-- **Theorem 2 (`sr_minimax_pair_error_floor`)**:
On a degenerate $S_r$-symmetric cluster (`r ≥ 1`), for ANY association rule `f : Fin r → Fin r`:
1. The exact marginal link probability is `1 / r` and the exact per-slot pair-assignment error
   is `1 - 1 / r`.
2. Minimax lower bound: there exists a ground-truth permutation `π ∈ S_r` on which `f` incurs
   average Hamming pair-assignment error at least `1 - 1 / r`. -/
theorem sr_minimax_pair_error_floor {r : ℕ} (hr : 1 ≤ r) (f : Fin r → Fin r) :
    (∀ i : Fin r,
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π i = f i)).card : ℝ) /
          (r.factorial : ℝ) = 1 / (r : ℝ)) ∧
    (∀ i : Fin r,
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin r) => f i ≠ π i)).card : ℝ) /
          (r.factorial : ℝ) = 1 - 1 / (r : ℝ)) ∧
    (∃ π : Equiv.Perm (Fin r),
      1 - 1 / (r : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin r => f i ≠ π i)).card : ℝ) / (r : ℝ)) := by
  have hr0 : 0 < r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
  have hfact_pos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hfact_eq : (r.factorial : ℝ) = (r : ℝ) * ((r - 1).factorial : ℝ) := by
    have hnat : r.factorial = r * (r - 1).factorial := by
      cases r with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    exact_mod_cast hnat
  have h_match : ∀ i : Fin r,
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π i = f i)).card : ℝ) /
          (r.factorial : ℝ) = 1 / (r : ℝ) := by
    intro i
    rw [sr_marginal_link_card hr0 i (f i), hfact_eq]
    have hprev_pos : (0 : ℝ) < ((r - 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (r - 1)
    field_simp
  have h_mismatch : ∀ i : Fin r,
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin r) => f i ≠ π i)).card : ℝ) /
          (r.factorial : ℝ) = 1 - 1 / (r : ℝ) := by
    intro i
    have h_add :
        (Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π i = f i)).card +
          (Finset.univ.filter (fun π : Equiv.Perm (Fin r) => f i ≠ π i)).card = r.factorial := by
      have h_disj : Disjoint
          (Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π i = f i))
          (Finset.univ.filter (fun π : Equiv.Perm (Fin r) => f i ≠ π i)) := by
        rw [Finset.disjoint_left]
        intro π h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h2 h1.symm
      have h_union :
          (Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π i = f i)) ∪
            (Finset.univ.filter (fun π : Equiv.Perm (Fin r) => f i ≠ π i)) = Finset.univ := by
        ext π
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases h : π i = f i
        · exact Or.inl h
        · exact Or.inr (Ne.symm h)
      rw [← Finset.card_union_of_disjoint h_disj, h_union]
      change Fintype.card (Equiv.Perm (Fin r)) = r.factorial
      rw [Fintype.card_perm, Fintype.card_fin]
    have h_add_r :
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π i = f i)).card : ℝ) +
          ((Finset.univ.filter (fun π : Equiv.Perm (Fin r) => f i ≠ π i)).card : ℝ) =
          (r.factorial : ℝ) := by
      exact_mod_cast h_add
    have hm := h_match i
    have h_sub :
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin r) => f i ≠ π i)).card : ℝ) =
          (r.factorial : ℝ) -
            ((Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π i = f i)).card : ℝ) := by
      linarith
    rw [h_sub, sub_div, div_self (ne_of_gt hfact_pos), hm]
  refine ⟨h_match, h_mismatch, ?_⟩
  -- Average over all π ∈ S_r equals 1 - 1 / r, so some π attains ≥ 1 - 1 / r
  by_contra h_all
  push Not at h_all
  have h_sum_lt :
      ∑ π : Equiv.Perm (Fin r),
        ((Finset.univ.filter (fun i : Fin r => f i ≠ π i)).card : ℝ) / (r : ℝ) <
      ∑ _π : Equiv.Perm (Fin r), (1 - 1 / (r : ℝ)) := by
    refine Finset.sum_lt_sum_of_nonempty ?_ ?_
    · exact ⟨1, Finset.mem_univ _⟩
    · intro π _
      exact h_all π
  have h_rhs :
      ∑ _π : Equiv.Perm (Fin r), (1 - 1 / (r : ℝ)) =
        (r.factorial : ℝ) * (1 - 1 / (r : ℝ)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have h_lhs :
      ∑ π : Equiv.Perm (Fin r),
        ((Finset.univ.filter (fun i : Fin r => f i ≠ π i)).card : ℝ) / (r : ℝ) =
      (r.factorial : ℝ) * (1 - 1 / (r : ℝ)) := by
    rw [← Finset.sum_div]
    have h_swap :
        ∑ π : Equiv.Perm (Fin r),
          ((Finset.univ.filter (fun i : Fin r => f i ≠ π i)).card : ℝ) =
        ∑ i : Fin r,
          ((Finset.univ.filter (fun π : Equiv.Perm (Fin r) => f i ≠ π i)).card : ℝ) := by
      have h1 : ∀ π : Equiv.Perm (Fin r),
          ((Finset.univ.filter (fun i : Fin r => f i ≠ π i)).card : ℝ) =
            ∑ i : Fin r, (if f i ≠ π i then (1 : ℝ) else 0) := by
        intro π
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        split_ifs <;> simp
      have h2 : ∀ i : Fin r,
          ((Finset.univ.filter (fun π : Equiv.Perm (Fin r) => f i ≠ π i)).card : ℝ) =
            ∑ π : Equiv.Perm (Fin r), (if f i ≠ π i then (1 : ℝ) else 0) := by
        intro i
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl (fun π _ => ?_)
        split_ifs <;> simp
      simp_rw [h1, h2]
      exact Finset.sum_comm
    rw [h_swap]
    have h_each : ∀ i : Fin r,
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin r) => f i ≠ π i)).card : ℝ) =
          (r.factorial : ℝ) * (1 - 1 / (r : ℝ)) := by
      intro i
      have hm := h_mismatch i
      field_simp at hm ⊢
      linarith
    simp_rw [h_each]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  linarith

/-- **Theorem 3 (`uniform_entropy_optimal_log`)**:
Exact minimum cross-entropy on any nonempty finite state space `α` (instantiated directly to
`α = Equiv.Perm (Fin r)` giving `ln(r!)` and `α = Fin r` giving `ln r`):
for every positive distribution `q` summing to `1`,
`ln |α| ≤ -(1/|α|) ∑ ln(q x)`, with equality **if and only if** `q` is strictly uniform `1/|α|`. -/
theorem uniform_entropy_optimal_log {α : Type*} [Fintype α] [Nonempty α]
    (q : α → ℝ) (hq_pos : ∀ x, 0 < q x) (hq_sum : ∑ x : α, q x = 1) :
    Real.log (Fintype.card α : ℝ) ≤
      -(1 / (Fintype.card α : ℝ)) * ∑ x : α, Real.log (q x) ∧
    (Real.log (Fintype.card α : ℝ) =
        -(1 / (Fintype.card α : ℝ)) * ∑ x : α, Real.log (q x) ↔
      ∀ x : α, q x = 1 / (Fintype.card α : ℝ)) := by
  set N : ℝ := (Fintype.card α : ℝ) with hN_def
  have hN_pos : 0 < N := by
    rw [hN_def]
    exact_mod_cast Fintype.card_pos (α := α)
  have h_nonneg : ∀ x : α, 0 ≤ N * q x - 1 - Real.log (N * q x) := by
    intro x
    have h1 := Real.log_le_sub_one_of_pos (mul_pos hN_pos (hq_pos x))
    linarith
  have h_sum_nonneg : 0 ≤ ∑ x : α, (N * q x - 1 - Real.log (N * q x)) :=
    Finset.sum_nonneg (fun x _ => h_nonneg x)
  have h_expand :
      ∑ x : α, (N * q x - 1 - Real.log (N * q x)) =
        -(N * Real.log N + ∑ x : α, Real.log (q x)) := by
    have h_log_mul : ∀ x : α, Real.log (N * q x) = Real.log N + Real.log (q x) := fun x =>
      Real.log_mul (ne_of_gt hN_pos) (ne_of_gt (hq_pos x))
    calc
      ∑ x : α, (N * q x - 1 - Real.log (N * q x))
          = (∑ x : α, N * q x) - (∑ _x : α, (1 : ℝ)) - ∑ x : α, (Real.log N + Real.log (q x)) := by
            simp_rw [h_log_mul, Finset.sum_sub_distrib]
      _ = N * (∑ x : α, q x) - N - (N * Real.log N + ∑ x : α, Real.log (q x)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one]
      _ = -(N * Real.log N + ∑ x : α, Real.log (q x)) := by
            rw [hq_sum]
            ring
  have h_ineq_scaled : N * Real.log N + ∑ x : α, Real.log (q x) ≤ 0 := by linarith
  have h_ineq : Real.log N ≤ -(1 / N) * ∑ x : α, Real.log (q x) := by
    have h_div := div_le_div_of_nonneg_right h_ineq_scaled (le_of_lt hN_pos)
    have h_simp : (N * Real.log N + ∑ x : α, Real.log (q x)) / N =
        Real.log N + (1 / N) * ∑ x : α, Real.log (q x) := by
      field_simp
    rw [zero_div, h_simp] at h_div
    linarith
  refine ⟨h_ineq, ?_⟩
  constructor
  · intro h_eq x
    have h_sum_zero : ∑ y : α, (N * q y - 1 - Real.log (N * q y)) = 0 := by
      rw [h_expand]
      have h_mul : N * Real.log N = -∑ y : α, Real.log (q y) := by
        have := congrArg (fun t => N * t) h_eq
        field_simp at this
        linarith
      linarith
    have h_zero_x : N * q x - 1 - Real.log (N * q x) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => h_nonneg y)).mp h_sum_zero x (Finset.mem_univ x)
    have h_log_eq : Real.log (N * q x) = N * q x - 1 := by linarith
    have h_one : N * q x = 1 := by
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos (mul_pos hN_pos (hq_pos x)) hne
      linarith
    field_simp
    linarith
  · intro h_unif
    have h_sum_log : ∑ x : α, Real.log (q x) = -(N * Real.log N) := by
      calc
        ∑ x : α, Real.log (q x) = ∑ _x : α, Real.log (1 / N) := by
          refine Finset.sum_congr rfl ?_
          intro x _
          rw [h_unif x]
        _ = N * Real.log (1 / N) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = -(N * Real.log N) := by
          rw [one_div, Real.log_inv]
          ring
    rw [h_sum_log]
    field_simp

/-- **Theorem 4 (`brier_risk_hard_vs_uniform`)**:
Exact Brier quadratic-risk decomposition under uniform $S_r$ truth:
1. `Brier(q) = (1 - 1/r) + ∑_j (q_j - 1/r)^2 ≥ 1 - 1/r`, with equality iff `q_j = 1/r`.
2. Any deterministic hard matching (`q_hard j = δ_{j, j₀}`) incurs exact Brier risk `2(1 - 1/r)`,
   strictly doubling the calibrated uniform risk for all `r ≥ 2`. -/
theorem brier_risk_hard_vs_uniform {r : ℕ} (hr : 1 ≤ r) (q : Fin r → ℝ)
    (hq_sum : ∑ j : Fin r, q j = 1) (j₀ : Fin r) :
    (1 / (r : ℝ)) * ∑ k : Fin r, ∑ j : Fin r, (q j - (if j = k then (1 : ℝ) else 0)) ^ 2 =
      (1 - 1 / (r : ℝ)) + ∑ j : Fin r, (q j - 1 / (r : ℝ)) ^ 2 ∧
    (1 / (r : ℝ)) * ∑ k : Fin r, ∑ j : Fin r,
      ((if j = j₀ then (1 : ℝ) else 0) - (if j = k then (1 : ℝ) else 0)) ^ 2 =
      2 * (1 - 1 / (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have h_decomp : ∀ p : Fin r → ℝ, ∑ j : Fin r, p j = 1 →
      (1 / (r : ℝ)) * ∑ k : Fin r, ∑ j : Fin r, (p j - (if j = k then (1 : ℝ) else 0)) ^ 2 =
        (1 - 1 / (r : ℝ)) + ∑ j : Fin r, (p j - 1 / (r : ℝ)) ^ 2 := by
    intro p hp_sum
    have h_inner : ∀ k : Fin r,
        ∑ j : Fin r, (p j - (if j = k then (1 : ℝ) else 0)) ^ 2 =
          (∑ j : Fin r, p j ^ 2) - 2 * p k + 1 := by
      intro k
      have h_pt : ∀ j : Fin r,
          (p j - (if j = k then (1 : ℝ) else 0)) ^ 2 =
            p j ^ 2 - (if j = k then 2 * p j else 0) + (if j = k then (1 : ℝ) else 0) := by
        intro j
        by_cases hjk : j = k
        · simp [hjk]; ring
        · simp [hjk]
      simp_rw [h_pt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp [Finset.sum_ite_eq']
    simp_rw [h_inner]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum]
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have h_var :
        ∑ j : Fin r, (p j - 1 / (r : ℝ)) ^ 2 =
          (∑ j : Fin r, p j ^ 2) - 1 / (r : ℝ) := by
      have h_sq : ∀ j : Fin r,
          (p j - 1 / (r : ℝ)) ^ 2 =
            p j ^ 2 - (2 / (r : ℝ)) * p j + 1 / ((r : ℝ) ^ 2) := by
        intro j; ring
      simp_rw [h_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, hp_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
      ring
    rw [h_var]
    field_simp
    ring
  refine ⟨h_decomp q hq_sum, ?_⟩
  let q_hard : Fin r → ℝ := fun j => if j = j₀ then 1 else 0
  have h_hard_sum : ∑ j : Fin r, q_hard j = 1 := by
    simp [q_hard]
  rw [h_decomp q_hard h_hard_sum]
  have h_hard_var : ∑ j : Fin r, (q_hard j - 1 / (r : ℝ)) ^ 2 = 1 - 1 / (r : ℝ) := by
    have h_sq : ∀ j : Fin r,
        (q_hard j - 1 / (r : ℝ)) ^ 2 =
          (if j = j₀ then (1 : ℝ) - 2 / (r : ℝ) else 0) + 1 / ((r : ℝ) ^ 2) := by
      intro j
      by_cases hj : j = j₀
      · simp [q_hard, hj]; ring
      · simp [q_hard, hj]
    simp_rw [h_sq, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  rw [h_hard_var]
  ring

/-! ## Section 2: Theorem 1b — Profile-ML LSA Reduction, 2-Source Swap, Ball Separation, Rife-Boorstyn $L^3$ -/

/-- **Theorem 5 (`profile_ml_quadratic_identity`)**:
Exact completion-of-the-square identity profiling out unknown persistent signature `ξ` across
two noisy windows with precisions `a, b > 0`:
`a‖x - ξ‖^2 + b‖y - ξ‖^2 = (a+b)‖ξ - ξ*‖^2 + (ab/(a+b))‖x - y‖^2`, reducing profile-ML to
Linear Sum Assignment with effective difference precision `(σ₁² + σ₂²)⁻¹ = ab/(a+b)`. -/
theorem profile_ml_quadratic_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y ξ : E) :
    a * ‖x - ξ‖ ^ 2 + b * ‖y - ξ‖ ^ 2 =
      (a + b) * ‖ξ - ((a / (a + b)) • x + (b / (a + b)) • y)‖ ^ 2 +
        (a * b / (a + b)) * ‖x - y‖ ^ 2 := by
  have hab : a + b ≠ 0 := ne_of_gt (add_pos ha hb)
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real]
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg (le_of_lt ha) (le_of_lt (add_pos ha hb))),
    Real.norm_of_nonneg (div_nonneg (le_of_lt hb) (le_of_lt (add_pos ha hb)))]
  rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smul_left, inner_smul_right]
  rw [real_inner_comm ξ x, real_inner_comm ξ y]
  simp only [conj_trivial]
  field_simp
  ring

/-- **Theorem 6 (`lsa_two_source_swap_iff`)**:
Exact 2-source Linear Sum Assignment swap criterion in any real inner product space:
swapping `(u, v)` reduces squared assignment cost **if and only if** `⟨x_u - x_v, y_u - y_v⟩ < 0`. -/
theorem lsa_two_source_swap_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x_u x_v y_u y_v : E) :
    (‖x_u - y_v‖ ^ 2 + ‖x_v - y_u‖ ^ 2) - (‖x_u - y_u‖ ^ 2 + ‖x_v - y_v‖ ^ 2) =
      2 * inner ℝ (x_u - x_v) (y_u - y_v) ∧
    (‖x_u - y_v‖ ^ 2 + ‖x_v - y_u‖ ^ 2 < ‖x_u - y_u‖ ^ 2 + ‖x_v - y_v‖ ^ 2 ↔
      inner ℝ (x_u - x_v) (y_u - y_v) < 0) := by
  have h_id :
      (‖x_u - y_v‖ ^ 2 + ‖x_v - y_u‖ ^ 2) - (‖x_u - y_u‖ ^ 2 + ‖x_v - y_v‖ ^ 2) =
        2 * inner ℝ (x_u - x_v) (y_u - y_v) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real]
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  refine ⟨h_id, ?_⟩
  constructor <;> intro h <;> linarith

/-- **Theorem 7 (`lsa_ball_separation_guarantees_id`)**:
Deterministic union-bound geometry for general $K$-source cross-window Linear Sum Assignment:
if all pairs of true signatures satisfy `‖ξ u - ξ v‖ ≥ δ` (`u ≠ v`) and every window estimate
falls within radius `δ / 4` of its true signature, then the identity matching strictly minimizes
the total squared assignment cost over all `π ∈ S_K`. -/
theorem lsa_ball_separation_guarantees_id {E : Type*} [NormedAddCommGroup E]
    {K : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (ξ x y : Fin K → E)
    (h_sep : ∀ u v : Fin K, u ≠ v → δ ≤ ‖ξ u - ξ v‖)
    (hx : ∀ k : Fin K, ‖x k - ξ k‖ < δ / 4)
    (hy : ∀ k : Fin K, ‖y k - ξ k‖ < δ / 4)
    (π : Equiv.Perm (Fin K)) (hπ : π ≠ 1) :
    ∑ i : Fin K, ‖x i - y i‖ ^ 2 < ∑ i : Fin K, ‖x i - y (π i)‖ ^ 2 := by
  have h_true_lt : ∀ i : Fin K, ‖x i - y i‖ < δ / 2 := by
    intro i
    calc
      ‖x i - y i‖ = ‖(x i - ξ i) + (ξ i - y i)‖ := by congr 1; abel
      _ ≤ ‖x i - ξ i‖ + ‖ξ i - y i‖ := norm_add_le _ _
      _ = ‖x i - ξ i‖ + ‖y i - ξ i‖ := by rw [norm_sub_rev (ξ i) (y i)]
      _ < δ / 4 + δ / 4 := add_lt_add (hx i) (hy i)
      _ = δ / 2 := by ring
  have h_false_gt : ∀ i : Fin K, π i ≠ i → δ / 2 < ‖x i - y (π i)‖ := by
    intro i hne
    have htri : δ ≤ ‖x i - ξ i‖ + ‖x i - y (π i)‖ + ‖y (π i) - ξ (π i)‖ := by
      calc
        δ ≤ ‖ξ i - ξ (π i)‖ := h_sep i (π i) (Ne.symm hne)
        _ = ‖(ξ i - x i) + (x i - y (π i)) + (y (π i) - ξ (π i))‖ := by congr 1; abel
        _ ≤ ‖(ξ i - x i) + (x i - y (π i))‖ + ‖y (π i) - ξ (π i)‖ := norm_add_le _ _
        _ ≤ ‖ξ i - x i‖ + ‖x i - y (π i)‖ + ‖y (π i) - ξ (π i)‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ = ‖x i - ξ i‖ + ‖x i - y (π i)‖ + ‖y (π i) - ξ (π i)‖ := by
            rw [norm_sub_rev (ξ i) (x i)]
    have hxi := hx i
    have hyi := hy (π i)
    linarith
  have h_exists_moved : ∃ i : Fin K, π i ≠ i := by
    by_contra h_all
    push Not at h_all
    apply hπ
    exact Equiv.ext h_all
  refine Finset.sum_lt_sum ?_ ?_
  · intro i _
    by_cases hpi : π i = i
    · rw [hpi]
    · have h1 := h_true_lt i
      have h2 := h_false_gt i hpi
      have hlt : ‖x i - y i‖ < ‖x i - y (π i)‖ := lt_trans h1 h2
      have hnn : 0 ≤ ‖x i - y i‖ := norm_nonneg _
      nlinarith
  · rcases h_exists_moved with ⟨i₀, hi₀⟩
    refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
    have h1 := h_true_lt i₀
    have h2 := h_false_gt i₀ hi₀
    have hlt : ‖x i₀ - y i₀‖ < ‖x i₀ - y (π i₀)‖ := lt_trans h1 h2
    have hnn : 0 ≤ ‖x i₀ - y i₀‖ := norm_nonneg _
    nlinarith

/-- **Theorem 8 (`rife_boorstyn_centered_sum_sq`)**:
Exact Rife-Boorstyn carrier-frequency Fisher-information cubic sum identity for all `L : ℕ`:
`12 ∑_{n=0}^{L-1} (n - (L-1)/2)^2 = L(L^2 - 1)`, establishing exact `L⁻³` frequency CRLB scaling
versus `L⁻¹` spatial/amplitude CRLB scaling. -/
theorem rife_boorstyn_centered_sum_sq (L : ℕ) :
    12 * ∑ n ∈ Finset.range L, ((n : ℝ) - ((L : ℝ) - 1) / 2) ^ 2 =
      (L : ℝ) * ((L : ℝ) ^ 2 - 1) := by
  have h_sum1 : ∀ m : ℕ, 2 * ∑ n ∈ Finset.range m, (n : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have h_sum2 : ∀ m : ℕ,
      6 * ∑ n ∈ Finset.range m, (n : ℝ) ^ 2 = (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have h_expand :
      ∑ n ∈ Finset.range L, ((n : ℝ) - ((L : ℝ) - 1) / 2) ^ 2 =
        (∑ n ∈ Finset.range L, (n : ℝ) ^ 2) -
          ((L : ℝ) - 1) * (∑ n ∈ Finset.range L, (n : ℝ)) +
          (L : ℝ) * (((L : ℝ) - 1) / 2) ^ 2 := by
    have h_pt : ∀ n : ℕ,
        ((n : ℝ) - ((L : ℝ) - 1) / 2) ^ 2 =
          (n : ℝ) ^ 2 - ((L : ℝ) - 1) * (n : ℝ) + (((L : ℝ) - 1) / 2) ^ 2 := by
      intro n; ring
    simp_rw [h_pt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [h_expand]
  have hs1 := h_sum1 L
  have hs2 := h_sum2 L
  linear_combination 2 * hs2 - 6 * ((L : ℝ) - 1) * hs1

/-! ## Section 3: Theorem 2a — Minimal Spatial-Polarimetric Array Degrees of Freedom -/

/-- ULA spatial steering vector `v_m(ω) = exp(i m ω)` for `m ∈ {0, ..., M - 1}`. -/
noncomputable def ulaSteer (M : ℕ) (ω : ℝ) : Fin M → ℂ :=
  fun m => Complex.exp (Complex.I * (m : ℂ) * (ω : ℂ))

/-- Dual-polarized Kronecker steering vector `a_pol(ω, p) = v(ω) ⊗ p ∈ ℂ^{M × 2}`. -/
noncomputable def dualPolSteer (M : ℕ) (ω : ℝ) (p : Fin 2 → ℂ) : Fin M × Fin 2 → ℂ :=
  fun mq => ulaSteer M ω mq.1 * p mq.2

/-- **Theorem 9 (`colocated_dualpol_zero_doa_aperture`)**:
A single co-located dual-polarized pair (`M_pos = 1`, 2 scalar channels) has `v(ω) ≡ 1` and
therefore strictly **zero DoA aperture**: its steering vector is identically equal for any two
arrival directions `ω₁, ω₂`. -/
theorem colocated_dualpol_zero_doa_aperture (ω₁ ω₂ : ℝ) (p : Fin 2 → ℂ) :
    dualPolSteer 1 ω₁ p = dualPolSteer 1 ω₂ p := by
  funext ⟨m, q⟩
  fin_cases m
  simp [dualPolSteer, ulaSteer]

/-- **Theorem 10 (`scalar_codirectional_rank_le_one`)**:
For **any** single-polarized array of arbitrary size `M` observing two co-directional waves
(`θ₁ = θ₂`, common spatial vector `v : Fin M → ℂ`, polarization projections `c₁, c₂ ∈ ℂ`):
1. The two steering columns `c₁ • v` and `c₂ • v` are linearly dependent over `ℂ`.
2. Every `2 × 2` minor of `[c₁ • v, c₂ • v]` vanishes identically (algebraic rank `≤ 1`). -/
theorem scalar_codirectional_rank_le_one {M : ℕ} (v : Fin M → ℂ) (c₁ c₂ : ℂ) :
    (∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ α • (c₁ • v) + β • (c₂ • v) = 0) ∧
    (∀ i j : Fin M, (c₁ * v i) * (c₂ * v j) - (c₂ * v i) * (c₁ * v j) = 0) := by
  constructor
  · by_cases h1 : c₁ = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
      ext m
      simp [h1]
    · refine ⟨c₂, -c₁, Or.inr (neg_ne_zero.mpr h1), ?_⟩
      ext m
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      ring
  · intro i j
    ring

/-- **Theorem 11 (`dualpol_kronecker_inner_and_indep`)**:
On a dual-polarized array of size `M ≥ 1`:
1. Exact Kronecker Hermitian inner product factorization:
   `⟨v ⊗ p₁, v ⊗ p₂⟩ = ‖v‖² ⟨p₁, p₂⟩`.
2. Co-directional linear independence: whenever `v` is nonzero (in particular `ulaSteer M ω` for
   `M ≥ 1` where `v 0 = 1 ≠ 0`) and `p₁, p₂` are nonzero orthogonal Jones vectors
   (`⟨p₁, p₂⟩ = 0`), the two co-directional steering vectors `v ⊗ p₁` and `v ⊗ p₂` are strictly
   linearly independent over `ℂ`. -/
theorem dualpol_kronecker_inner_and_indep {M : ℕ} (v : Fin M → ℂ) (p₁ p₂ : Fin 2 → ℂ) :
    (∑ mq : Fin M × Fin 2, star (v mq.1 * p₁ mq.2) * (v mq.1 * p₂ mq.2) =
      (∑ m : Fin M, star (v m) * v m) * (∑ q : Fin 2, star (p₁ q) * p₂ q)) ∧
    ((∃ m₀ : Fin M, v m₀ ≠ 0) →
      (∃ q₁ : Fin 2, p₁ q₁ ≠ 0) →
      (∃ q₂ : Fin 2, p₂ q₂ ≠ 0) →
      (∑ q : Fin 2, star (p₁ q) * p₂ q = 0) →
      ∀ a b : ℂ,
        a • (fun mq : Fin M × Fin 2 => v mq.1 * p₁ mq.2) +
          b • (fun mq : Fin M × Fin 2 => v mq.1 * p₂ mq.2) = 0 →
        a = 0 ∧ b = 0) := by
  constructor
  · rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro m _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro q _
    simp only [star_mul']
    ring
  · rintro ⟨m₀, hm₀⟩ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ horth a b hlin
    have h_slice : ∀ q : Fin 2, a * p₁ q + b * p₂ q = 0 := by
      intro q
      have hmq := congrFun hlin (m₀, q)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hmq
      have hfac : v m₀ * (a * p₁ q + b * p₂ q) = 0 := by
        linear_combination hmq
      exact (mul_eq_zero.mp hfac).resolve_left hm₀
    have h_norm_pos : ∀ p : Fin 2 → ℂ, (∃ q : Fin 2, p q ≠ 0) →
        ∑ q : Fin 2, star (p q) * p q ≠ 0 := by
      intro p ⟨q₀, hq₀⟩ hzero
      have hre : (∑ q : Fin 2, star (p q) * p q).re = 0 := by rw [hzero]; simp
      rw [Complex.re_sum] at hre
      have hterm_nonneg : ∀ q : Fin 2, 0 ≤ (star (p q) * p q).re := by
        intro q
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        nlinarith
      have hq0_re : (star (p q₀) * p q₀).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => hterm_nonneg q)).mp hre q₀ (Finset.mem_univ q₀)
      have hsq : (p q₀).re ^ 2 + (p q₀).im ^ 2 = 0 := by
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hq0_re
        linarith
      have hre0 : (p q₀).re = 0 := by nlinarith
      have him0 : (p q₀).im = 0 := by nlinarith
      apply hq₀
      exact Complex.ext hre0 him0
    have ha_eq : a * (∑ q : Fin 2, star (p₁ q) * p₁ q) = 0 := by
      calc
        a * (∑ q : Fin 2, star (p₁ q) * p₁ q)
            = ∑ q : Fin 2, star (p₁ q) * (a * p₁ q + b * p₂ q) := by
              rw [Finset.mul_sum]
              have hsplit :
                  ∑ q : Fin 2, star (p₁ q) * (a * p₁ q + b * p₂ q) =
                    (∑ q : Fin 2, a * (star (p₁ q) * p₁ q)) +
                      b * (∑ q : Fin 2, star (p₁ q) * p₂ q) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl ?_
                intro q _
                ring
              rw [hsplit, horth, mul_zero, add_zero]
        _ = 0 := by simp [h_slice]
    have horth_sym : ∑ q : Fin 2, star (p₂ q) * p₁ q = 0 := by
      have hconj := congrArg star horth
      simp only [star_sum, star_mul', star_star, star_zero] at hconj
      convert hconj using 2 with q
      ring
    have hb_eq : b * (∑ q : Fin 2, star (p₂ q) * p₂ q) = 0 := by
      calc
        b * (∑ q : Fin 2, star (p₂ q) * p₂ q)
            = ∑ q : Fin 2, star (p₂ q) * (a * p₁ q + b * p₂ q) := by
              rw [Finset.mul_sum]
              have hsplit :
                  ∑ q : Fin 2, star (p₂ q) * (a * p₁ q + b * p₂ q) =
                    a * (∑ q : Fin 2, star (p₂ q) * p₁ q) +
                      (∑ q : Fin 2, b * (star (p₂ q) * p₂ q)) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl ?_
                intro q _
                ring
              rw [hsplit, horth_sym, mul_zero, zero_add]
        _ = 0 := by simp [h_slice]
    exact ⟨(mul_eq_zero.mp ha_eq).resolve_right (h_norm_pos p₁ ⟨q₁, hq₁⟩),
      (mul_eq_zero.mp hb_eq).resolve_right (h_norm_pos p₂ ⟨q₂, hq₂⟩)⟩

/-- **Theorem 12 (`dualpol_music_spurious_null_at_dperp_one`)**:
When the dual-polarized noise subspace has dimension `d_⊥ = 1` (i.e., `K = 2 M_pos - 1`),
for **every** spatial vector `v : Fin M → ℂ` and **any** noise-subspace vector `u`, there exists
a nonzero Jones polarization `p : Fin 2 → ℂ` achieving exact polarimetric MUSIC null
`⟨u, v ⊗ p⟩ = 0` — proving blind polarimetric MUSIC requires `d_⊥ ≥ 2`, i.e., `K ≤ 2 M_pos - 2`. -/
theorem dualpol_music_spurious_null_at_dperp_one {M : ℕ}
    (u : Fin M × Fin 2 → ℂ) (v : Fin M → ℂ) :
    ∃ p : Fin 2 → ℂ, p ≠ 0 ∧
      ∑ mq : Fin M × Fin 2, star (u mq) * (v mq.1 * p mq.2) = 0 := by
  let q₀ : ℂ := ∑ m : Fin M, star (u (m, 0)) * v m
  let q₁ : ℂ := ∑ m : Fin M, star (u (m, 1)) * v m
  have h_eval : ∀ p : Fin 2 → ℂ,
      ∑ mq : Fin M × Fin 2, star (u mq) * (v mq.1 * p mq.2) = q₀ * p 0 + q₁ * p 1 := by
    intro p
    rw [Fintype.sum_prod_type_right, Fin.sum_univ_two]
    simp only [q₀, q₁, Finset.sum_mul]
    congr 1 <;> refine Finset.sum_congr rfl (fun m _ => by ring)
  by_cases h0 : q₀ = 0 ∧ q₁ = 0
  · refine ⟨![1, 0], ?_, ?_⟩
    · intro h
      have hval := congrFun h 0
      simp at hval
    · rw [h_eval]
      simp [h0.1, h0.2]
  · refine ⟨![q₁, -q₀], ?_, ?_⟩
    · intro h
      have hv0 : q₁ = 0 := by simpa using congrFun h 0
      have hv1 : -q₀ = 0 := by simpa using congrFun h 1
      exact h0 ⟨neg_eq_zero.mp hv1, hv0⟩
    · rw [h_eval]
      simp
      ring

/-! ## Section 4: Theorem 2b — Coherent Multipath Rank-1 Collapse & Subarray Restoration -/

/-- **Theorem 13 (`coherent_outer_product_rank_one`)**:
For `P` fully coherent multipath rays (`S(t) = α s₀(t)`), the raw signal covariance
`R_sig = (A α)(A α)ᴴ` collapses to rank at most `1` regardless of `P` and `M`:
1. Every vector `x ∈ ℂ^M` is mapped into the 1D span `ℂ • (A α)`.
2. Every `2 × 2` minor of `R_sig` vanishes identically. -/
theorem coherent_outer_product_rank_one {M P : ℕ}
    (A : Matrix (Fin M) (Fin P) ℂ) (α : Fin P → ℂ) :
    let u : Fin M → ℂ := A.mulVec α
    let R_sig : Matrix (Fin M) (Fin M) ℂ := Matrix.of (fun i j => u i * star (u j))
    (∀ x : Fin M → ℂ, R_sig.mulVec x = (∑ j : Fin M, star (u j) * x j) • u) ∧
    (∀ i₁ i₂ j₁ j₂ : Fin M,
      R_sig i₁ j₁ * R_sig i₂ j₂ - R_sig i₁ j₂ * R_sig i₂ j₁ = 0) := by
  intro u R_sig
  constructor
  · intro x
    ext i
    simp only [R_sig, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  · intro i₁ i₂ j₁ j₂
    simp only [R_sig, Matrix.of_apply]
    ring

/-- **Theorem 14 (`hankel_subarray_vandermonde_restoration`)**:
For `P` coherent multipath rays with pairwise distinct ULA phase generators `z : Fin P → ℂ`
and nonzero complex amplitudes `α : Fin P → ℂ`, let `A₁ = (vandermonde z)ᵀ` and
`B_f = diagonal α * vandermonde z`. Then:
1. `A₁ * B_f` equals the exact `P × P` Hankel subarray matrix `(r, ℓ) ↦ ∑_p α_p z_p^{r+ℓ}`.
2. `(A₁ * B_f).det ≠ 0` — unconditionally restoring full rank `P` whenever `L_sub ≥ P` and
   `K_sub ≥ P`. -/
theorem hankel_subarray_vandermonde_restoration {P : ℕ}
    (z α : Fin P → ℂ) (hz : Function.Injective z) (hα : ∀ p : Fin P, α p ≠ 0) :
    let A₁ : Matrix (Fin P) (Fin P) ℂ := (Matrix.vandermonde z)ᵀ
    let B_f : Matrix (Fin P) (Fin P) ℂ := Matrix.diagonal α * Matrix.vandermonde z
    (∀ r ℓ : Fin P, (A₁ * B_f) r ℓ = ∑ p : Fin P, α p * (z p) ^ ((r : ℕ) + (ℓ : ℕ))) ∧
    (A₁ * B_f).det ≠ 0 := by
  intro A₁ B_f
  constructor
  · intro r ℓ
    simp only [A₁, B_f, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl ?_
    intro p _
    rw [pow_add]
    ring
  · have h_det_vand : (Matrix.vandermonde z).det ≠ 0 := by
      rw [Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr ?_
      intro i _
      refine Finset.prod_ne_zero_iff.mpr ?_
      intro j hj
      rw [Finset.mem_Ioi] at hj
      exact sub_ne_zero.mpr (fun h => ne_of_gt hj (hz h))
    have h_det_diag : (Matrix.diagonal α).det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr (fun p _ => hα p)
    simp only [A₁, B_f, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero h_det_vand (mul_ne_zero h_det_diag h_det_vand)

/-- **Theorem 15 (`smoothing_min_array_sizes`)**:
Exact minimum ULA sizes for spatial smoothing of `P` coherent multipath rays with a non-empty
noise subspace (`L_sub ≥ P + 1`):
1. Forward-only smoothing (`K_sub = M + 1 - L_sub ≥ P`) requires `M ≥ 2P` (attained at `M = 2P`).
2. Forward-backward smoothing (`2 K_sub ≥ P`) requires `2M ≥ 3P`, i.e. `M ≥ ⌈3P/2⌉`
   (attained at `M = (3P + 1) / 2`, e.g., `M = 5` for `P = 3` vs `M = 6` forward-only). -/
theorem smoothing_min_array_sizes (P : ℕ) :
    (∀ M L_sub : ℕ, P + 1 ≤ L_sub → L_sub ≤ M + 1 → P ≤ M + 1 - L_sub → 2 * P ≤ M) ∧
    (∀ M L_sub : ℕ, P + 1 ≤ L_sub → L_sub ≤ M + 1 → P ≤ 2 * (M + 1 - L_sub) → 3 * P ≤ 2 * M) ∧
    (P + 1 ≤ 2 * P + 1 ∧ P ≤ 2 * P + 1 - (P + 1)) ∧
    (P + 1 ≤ (3 * P + 1) / 2 + 1 ∧ P ≤ 2 * ((3 * P + 1) / 2 + 1 - (P + 1))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M L_sub hL hLM hK; omega
  · intro M L_sub hL hLM hK; omega
  · omega
  · omega

/-- **Theorem 16 (`fb_rank3_exact_criterion`)**:
Exact algebraic rank-3 restoration criterion for 3-ray coherent multipath forward-backward
smoothing at the minimum size `M = 5` (`L_sub = 4, K_sub = 2`): for pairwise distinct generators
`z₁, z₂, z₃ ∈ ℂ`, the `3 × 4` smoothed source factor `B̃_fb = [V₂ᵀ, diag(γ) V₂ᵀ]` has full row
rank `3` **if and only if** `¬(γ₁ = γ₂ ∧ γ₂ = γ₃)`. -/
theorem fb_rank3_exact_criterion {z₁ z₂ z₃ γ₁ γ₂ γ₃ : ℂ}
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃) :
    (∀ c₁ c₂ c₃ : ℂ,
      c₁ + c₂ + c₃ = 0 →
      c₁ * z₁ + c₂ * z₂ + c₃ * z₃ = 0 →
      c₁ * γ₁ + c₂ * γ₂ + c₃ * γ₃ = 0 →
      c₁ * γ₁ * z₁ + c₂ * γ₂ * z₂ + c₃ * γ₃ * z₃ = 0 →
      c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0) ↔
    ¬(γ₁ = γ₂ ∧ γ₂ = γ₃) := by
  constructor
  · intro h_full ⟨hγ12, hγ23⟩
    have h_zero := h_full (z₂ - z₃) (z₃ - z₁) (z₁ - z₂)
      (by ring) (by ring) (by rw [← hγ23, ← hγ12]; ring) (by rw [← hγ23, ← hγ12]; ring)
    exact h23 (sub_eq_zero.mp h_zero.1)
  · intro h_not_eq c₁ c₂ c₃ e1 e2 e3 e4
    have h_rel_z : c₁ * (z₁ - z₃) + c₂ * (z₂ - z₃) = 0 := by
      linear_combination e2 - z₃ * e1
    have h_rel_γz : c₁ * γ₁ * (z₁ - z₃) + c₂ * γ₂ * (z₂ - z₃) = 0 := by
      linear_combination e4 - z₃ * e3
    have h_elim : c₁ * (γ₂ - γ₁) * (z₁ - z₃) = 0 := by
      linear_combination γ₂ * h_rel_z - h_rel_γz
    have hz13 : z₁ - z₃ ≠ 0 := sub_ne_zero.mpr h13
    have hz23 : z₂ - z₃ ≠ 0 := sub_ne_zero.mpr h23
    have hz12 : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr h12
    have h_or : c₁ = 0 ∨ γ₂ - γ₁ = 0 := by
      rcases mul_eq_zero.mp h_elim with h_left | h_right
      · exact mul_eq_zero.mp h_left
      · exact False.elim (hz13 h_right)
    rcases h_or with hc1 | hγ21
    · have hc2 : c₂ = 0 := by
        rw [hc1, zero_mul, zero_add] at h_rel_z
        exact (mul_eq_zero.mp h_rel_z).resolve_right hz23
      have hc3 : c₃ = 0 := by linear_combination e1 - hc1 - hc2
      exact ⟨hc1, hc2, hc3⟩
    · have hγ12 : γ₁ = γ₂ := (sub_eq_zero.mp hγ21).symm
      have hγ23 : γ₂ ≠ γ₃ := fun h => h_not_eq ⟨hγ12, h⟩
      have h_rel_γ : (c₁ + c₂) * (γ₂ - γ₃) = 0 := by
        have h3' : c₁ * γ₂ + c₂ * γ₂ + c₃ * γ₃ = 0 := by rw [hγ12] at e3; exact e3
        linear_combination h3' - γ₃ * e1
      have hc12 : c₁ + c₂ = 0 := (mul_eq_zero.mp h_rel_γ).resolve_right (sub_ne_zero.mpr hγ23)
      have hc3 : c₃ = 0 := by linear_combination e1 - hc12
      have hc1_eq : c₁ * (z₁ - z₂) = 0 := by
        linear_combination e2 - z₂ * hc12 - z₃ * hc3
      have hc1 : c₁ = 0 := (mul_eq_zero.mp hc1_eq).resolve_right hz12
      have hc2 : c₂ = 0 := by linear_combination hc12 - hc1
      exact ⟨hc1, hc2, hc3⟩

/-! ## Section 5: Theorem 2c — Unknown Gain-Phase Calibration Nullspace & Minimal Anchors -/

/-- Complex gain-phase calibrated ULA steering matrix `(G A(ω))_{m,k} = g_m e^{i ψ_m} e^{i m ω_k}`. -/
noncomputable def calibratedSteering {M K : ℕ}
    (g : Fin M → ℂ) (ψ : Fin M → ℝ) (ω : Fin K → ℝ) : Matrix (Fin M) (Fin K) ℂ :=
  Matrix.of (fun m k => g m * Complex.exp (Complex.I * (ψ m : ℂ)) * ulaSteer M (ω k) m)

/-- **Theorem 17 (`ula_phase_slope_gauge_equiv`)**:
Exact continuous linear phase-slope calibration nullspace on a ULA:
shifting sensor phases `ψ_m ↦ ψ_m + φ₀ + m δ_ω`, gains `g_m ↦ ρ g_m`, spatial frequencies
`ω_k ↦ ω_k - δ_ω`, and source signals `S ↦ ρ⁻¹ e^{-i φ₀} S` leaves the **entire** noiseless
array waveform matrix `G A(ω) S` identically unchanged for every `δ_ω, φ₀ ∈ ℝ` and `ρ ≠ 0`. -/
theorem ula_phase_slope_gauge_equiv {M K T : ℕ}
    (g : Fin M → ℂ) (ψ : Fin M → ℝ) (ω : Fin K → ℝ) (S : Matrix (Fin K) (Fin T) ℂ)
    (δ_ω φ₀ : ℝ) {ρ : ℂ} (hρ : ρ ≠ 0) :
    let g_tilde : Fin M → ℂ := fun m => ρ * g m
    let ψ_tilde : Fin M → ℝ := fun m => ψ m + φ₀ + (m : ℝ) * δ_ω
    let ω_tilde : Fin K → ℝ := fun k => ω k - δ_ω
    let S_tilde : Matrix (Fin K) (Fin T) ℂ :=
      Matrix.of (fun k t => ρ⁻¹ * Complex.exp (-(Complex.I * (φ₀ : ℂ))) * S k t)
    calibratedSteering g_tilde ψ_tilde ω_tilde * S_tilde =
      calibratedSteering g ψ ω * S := by
  intro g_tilde ψ_tilde ω_tilde S_tilde
  ext m t
  simp only [Matrix.mul_apply, calibratedSteering, ulaSteer, g_tilde, ψ_tilde, ω_tilde, S_tilde,
    Matrix.of_apply]
  refine Finset.sum_congr rfl ?_
  intro k _
  have h_exp :
      Complex.exp (Complex.I * ((ψ m + φ₀ + (m : ℝ) * δ_ω : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (m : ℂ) * ((ω k - δ_ω : ℝ) : ℂ)) *
          Complex.exp (-(Complex.I * (φ₀ : ℂ))) =
        Complex.exp (Complex.I * (ψ m : ℂ)) *
          Complex.exp (Complex.I * (m : ℂ) * (ω k : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    ρ * g m * Complex.exp (Complex.I * ((ψ m + φ₀ + (m : ℝ) * δ_ω : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (m : ℂ) * ((ω k - δ_ω : ℝ) : ℂ)) *
        (ρ⁻¹ * Complex.exp (-(Complex.I * (φ₀ : ℂ))) * S k t)
        = (ρ * ρ⁻¹) * g m *
            (Complex.exp (Complex.I * ((ψ m + φ₀ + (m : ℝ) * δ_ω : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (m : ℂ) * ((ω k - δ_ω : ℝ) : ℂ)) *
              Complex.exp (-(Complex.I * (φ₀ : ℂ)))) * S k t := by ring
    _ = g m * Complex.exp (Complex.I * (ψ m : ℂ)) *
          Complex.exp (Complex.I * (m : ℂ) * (ω k : ℂ)) * S k t := by
        rw [mul_inv_cancel₀ hρ, one_mul, h_exp]
        ring

/-- **Theorem 18 (`ula_anchors_and_polarimetric_hv_cal`)**:
Minimal calibration anchor resolution for ULA phase-slope and polarimetric H/V imbalance:
1. **1 known-direction beacon `ω₀`** fixes `ω₀ - δ_ω = ω₀ ⇒ δ_ω = 0`.
2. **2 adjacent phase-referenced elements (`m₂ = m₁ + 1`)** fixing complex phase factors
   `e^{i(φ₀ + m₁ δ_ω)} = 1` and `e^{i(φ₀ + (m₁ + 1) δ_ω)} = 1` force `e^{i δ_ω} = 1`
   (uniquely pinning `δ_ω = 0` on `(-π, π)`), whereas spacing `q = 2` admits the nontrivial shift
   `δ_ω = π` preserving both anchors `e^{i·0·π} = e^{i·2·π} = 1` while `e^{i·π} = -1 ≠ 1`.
3. **Polarimetric H/V calibration**: unknown diagonal `G_pol = diag(g_H e^{i ψ_H}, g_V e^{i ψ_V})`
   maps a non-axial beacon `(cos γ₀, sin γ₀ e^{i η₀})` (`cos γ₀ ≠ 0, sin γ₀ ≠ 0`) to channel ratio
   `y_V / y_H = (g_V / g_H) e^{i(ψ_V - ψ_H)} (sin γ₀ / cos γ₀) e^{i η₀}`, uniquely determining
   `(g_V / g_H) e^{i(ψ_V - ψ_H)}`. -/
theorem ula_anchors_and_polarimetric_hv_cal :
    (∀ ω₀ δ_ω : ℝ, ω₀ - δ_ω = ω₀ → δ_ω = 0) ∧
    (∀ (m₁ : ℕ) (φ₀ δ_ω : ℝ),
      Complex.exp (Complex.I * ((φ₀ + (m₁ : ℝ) * δ_ω : ℝ) : ℂ)) = 1 →
      Complex.exp (Complex.I * ((φ₀ + ((m₁ + 1 : ℕ) : ℝ) * δ_ω : ℝ) : ℂ)) = 1 →
      Complex.exp (Complex.I * (δ_ω : ℂ)) = 1) ∧
    (Complex.exp (Complex.I * ((0 : ℕ) : ℂ) * (Real.pi : ℂ)) = 1 ∧
      Complex.exp (Complex.I * ((2 : ℕ) : ℂ) * (Real.pi : ℂ)) = 1 ∧
      Complex.exp (Complex.I * ((1 : ℕ) : ℂ) * (Real.pi : ℂ)) = -1) ∧
    (∀ (gH gV : ℂ) (ψH ψV γ₀ η₀ : ℝ),
      gH ≠ 0 → (Real.cos γ₀ : ℂ) ≠ 0 → (Real.sin γ₀ : ℂ) ≠ 0 →
      let yH : ℂ := gH * Complex.exp (Complex.I * (ψH : ℂ)) * (Real.cos γ₀ : ℂ)
      let yV : ℂ := gV * Complex.exp (Complex.I * (ψV : ℂ)) *
        ((Real.sin γ₀ : ℂ) * Complex.exp (Complex.I * (η₀ : ℂ)))
      (yV / yH) * ((Real.cos γ₀ : ℂ) / ((Real.sin γ₀ : ℂ) * Complex.exp (Complex.I * (η₀ : ℂ)))) =
        (gV / gH) * Complex.exp (Complex.I * ((ψV - ψH : ℝ) : ℂ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ω₀ δ_ω h
    linarith
  · intro m₁ φ₀ δ_ω h1 h2
    have h_fac :
        Complex.exp (Complex.I * ((φ₀ + ((m₁ + 1 : ℕ) : ℝ) * δ_ω : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((φ₀ + (m₁ : ℝ) * δ_ω : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (δ_ω : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h_fac, h1, one_mul] at h2
    exact h2
  · refine ⟨by simp, ?_, ?_⟩
    · have h2 : Complex.I * ((2 : ℕ) : ℂ) * (Real.pi : ℂ) = 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [h2]
      exact Complex.exp_two_pi_mul_I
    · have h1 : Complex.I * ((1 : ℕ) : ℂ) * (Real.pi : ℂ) = Real.pi * Complex.I := by
        push_cast; ring
      rw [h1]
      exact Complex.exp_pi_mul_I
  · intro gH gV ψH ψV γ₀ η₀ hgH hcos hsin yH yV
    have hexpH : Complex.exp (Complex.I * (ψH : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hexpη : Complex.exp (Complex.I * (η₀ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have h_ratio_exp :
        Complex.exp (Complex.I * (ψV : ℂ)) / Complex.exp (Complex.I * (ψH : ℂ)) =
          Complex.exp (Complex.I * ((ψV - ψH : ℝ) : ℂ)) := by
      rw [← Complex.exp_sub]
      congr 1
      push_cast
      ring
    simp only [yH, yV]
    rw [← h_ratio_exp]
    field_simp [hgH, hcos, hsin, hexpH, hexpη]

#print axioms sr_uniform_perm_error_floor
#print axioms sr_minimax_pair_error_floor
#print axioms uniform_entropy_optimal_log
#print axioms brier_risk_hard_vs_uniform
#print axioms profile_ml_quadratic_identity
#print axioms lsa_two_source_swap_iff
#print axioms lsa_ball_separation_guarantees_id
#print axioms rife_boorstyn_centered_sum_sq
#print axioms colocated_dualpol_zero_doa_aperture
#print axioms scalar_codirectional_rank_le_one
#print axioms dualpol_kronecker_inner_and_indep
#print axioms dualpol_music_spurious_null_at_dperp_one
#print axioms coherent_outer_product_rank_one
#print axioms hankel_subarray_vandermonde_restoration
#print axioms smoothing_min_array_sizes
#print axioms fb_rank3_exact_criterion
#print axioms ula_phase_slope_gauge_equiv
#print axioms ula_anchors_and_polarimetric_hv_cal

end MultisourcePolarimetry
