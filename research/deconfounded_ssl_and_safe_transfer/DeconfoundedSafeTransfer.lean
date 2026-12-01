import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Track U5 Formal Verification: Deconfounded Physical SSL, Three-Way Adaptation
# Decomposition, and Minimax-Safe Feedback Transfer under Nonparametric Distortion

Self-contained, zero-`sorry`, zero-warning, standard-axioms-only Lean 4.36.0
formalization of the 18 core theorems establishing Theorems 1, 2, and 3 in
`research/deconfounded_ssl_and_safe_transfer/THEORY.md`:

- **Section 1 (Theorem 1a — Spurious-Shortcut Dominance in Naive Cross-Window SSL)**:
  1. `shortcut_beats_phys_pred_loss`
  2. `shortcut_beats_phys_gaussian_mi`
  3. `shortcut_dominates_rank1_weighted_correlation`
  4. `pure_shortcut_same_file_swap_zero_sensitivity`

- **Section 2 (Theorem 1b — Three-Part Deconfounded Physical Objective)**:
  5. `gauge_projection_strips_dc_and_scale`
  6. `within_session_permutation_annihilates_nuisance_cov`
  7. `within_session_nuisance_leakage_strictly_hurts_corr`
  8. `action_diversity_annihilates_nuisance_leakage`
  9. `action_operator_conjugacy_and_swap_gap`

- **Section 3 (Theorem 2 — Exact 2x2 Factorial Three-Way Adaptation Decomposition)**:
  10. `factorial_two_by_two_contrast_recovery`
  11. `factorial_walsh_hadamard_parseval`
  12. `pure_memorization_and_calibration_signatures`
  13. `equivariant_operator_necessary_and_sufficient`

- **Section 4 (Theorem 3 — Minimax-Safe Feedback Transfer Cone & Residual Gate)**:
  14. `misspecified_linear_risk_identity_and_wc_bound`
  15. `naive_ls_ill_conditioned_blowup_witness`
  16. `minimax_abs_cone_fallback_outside`
  17. `minimax_abs_cone_strict_gain_inside`
  18. `prior_adversarial_cone_kkt_and_residual_gate`
-/

namespace DeconfoundedSafeTransfer

open scoped BigOperators Matrix RealInnerProductSpace

/-! ## Section 1: Theorem 1a — Spurious-Shortcut Dominance in Naive Cross-Window SSL -/

/-- Effective squared canonical correlation `r²(γ) = γ / (1 + γ)` as a function of SNR `γ ≥ 0`. -/
noncomputable def effR2 (γ : ℝ) : ℝ := γ / (1 + γ)

/-- **Theorem 1 (`shortcut_beats_phys_pred_loss` — Thm 1a)**:
Whenever spurious persistence SNR strictly exceeds physical SNR (`γ_s > γ_p ≥ 0`),
the spurious mode yields strictly higher squared canonical correlation and strictly
lower whitened reduced-rank predictive loss `D - r²`. -/
theorem shortcut_beats_phys_pred_loss (D γ_s γ_p : ℝ)
    (hp : 0 ≤ γ_p) (hgt : γ_p < γ_s) :
    effR2 γ_s - effR2 γ_p = (γ_s - γ_p) / ((1 + γ_s) * (1 + γ_p)) ∧
    effR2 γ_p < effR2 γ_s ∧
    D - effR2 γ_s < D - effR2 γ_p := by
  have hs1 : 0 < 1 + γ_s := by linarith
  have hp1 : 0 < 1 + γ_p := by linarith
  have hdiff : effR2 γ_s - effR2 γ_p = (γ_s - γ_p) / ((1 + γ_s) * (1 + γ_p)) := by
    unfold effR2
    field_simp
    ring
  have hpos : 0 < effR2 γ_s - effR2 γ_p := by
    rw [hdiff]
    exact div_pos (by linarith) (mul_pos hs1 hp1)
  exact ⟨hdiff, by linarith, by linarith⟩

/-- **Theorem 2 (`shortcut_beats_phys_gaussian_mi` — Thm 1a)**:
For `γ_s > γ_p ≥ 0`, Gaussian mutual information `(1/2) log(1 + γ)` strictly prefers
the spurious coordinate over the physical coordinate with exact gap `(1/2) log((1+γ_s)/(1+γ_p)) > 0`. -/
theorem shortcut_beats_phys_gaussian_mi (γ_s γ_p : ℝ)
    (hp : 0 ≤ γ_p) (hgt : γ_p < γ_s) :
    (1 / 2 : ℝ) * Real.log (1 + γ_s) - (1 / 2 : ℝ) * Real.log (1 + γ_p) =
      (1 / 2 : ℝ) * Real.log ((1 + γ_s) / (1 + γ_p)) ∧
    (1 / 2 : ℝ) * Real.log (1 + γ_p) < (1 / 2 : ℝ) * Real.log (1 + γ_s) := by
  have hs1 : 0 < 1 + γ_s := by linarith
  have hp1 : 0 < 1 + γ_p := by linarith
  have hlog_div : Real.log ((1 + γ_s) / (1 + γ_p)) = Real.log (1 + γ_s) - Real.log (1 + γ_p) :=
    Real.log_div (ne_of_gt hs1) (ne_of_gt hp1)
  have hlog_lt : Real.log (1 + γ_p) < Real.log (1 + γ_s) :=
    Real.log_lt_log hp1 (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 3 (`shortcut_dominates_rank1_weighted_correlation` — Thm 1a)**:
Under any unit-norm rank-1 allocation across physical and spurious coordinates
(`∑ i, a_i + ∑ j, b_j = 1`, `a_i, b_j ≥ 0`), if the peak spurious canonical
correlation `r_smax` strictly dominates every physical correlation `r_p i`, then
the achieved correlation is bounded by `r_smax` and strictly less whenever any
nonzero weight is placed on physical coordinates. -/
theorem shortcut_dominates_rank1_weighted_correlation
    {dp ds : ℕ} (r_p : Fin dp → ℝ) (r_s : Fin ds → ℝ) (r_smax : ℝ)
    (a : Fin dp → ℝ) (b : Fin ds → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hsum : (∑ i, a i) + (∑ j, b j) = 1)
    (hdom_p : ∀ i, r_p i < r_smax) (hdom_s : ∀ j, r_s j ≤ r_smax) :
    (∑ i, a i * r_p i) + (∑ j, b j * r_s j) ≤ r_smax ∧
    ((∃ i, 0 < a i) → (∑ i, a i * r_p i) + (∑ j, b j * r_s j) < r_smax) := by
  have hle_p : ∑ i, a i * r_p i ≤ ∑ i, a i * r_smax :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_of_lt (hdom_p i)) (ha i)
  have hle_s : ∑ j, b j * r_s j ≤ ∑ j, b j * r_smax :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hdom_s j) (hb j)
  have htot : (∑ i, a i * r_smax) + (∑ j, b j * r_smax) = r_smax := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, hsum, one_mul]
  refine ⟨by linarith, ?_⟩
  rintro ⟨i0, hi0⟩
  have hlt_p : ∑ i, a i * r_p i < ∑ i, a i * r_smax :=
    Finset.sum_lt_sum
      (fun i _ => mul_le_mul_of_nonneg_left (le_of_lt (hdom_p i)) (ha i))
      ⟨i0, Finset.mem_univ i0, mul_lt_mul_of_pos_left (hdom_p i0) hi0⟩
  linarith

/-- **Theorem 4 (`pure_shortcut_same_file_swap_zero_sensitivity` — Thm 1a)**:
When a rank-`r` encoder collapses onto the spurious subspace (`P * U_p = 0`, `Q * U_p = 0`),
every measurable critic `ψ(P W₁, Q W₂)` produces the exact same output on a valid
same-file pair `(W₁, W₂)` and on a physically swapped same-file pair `(W₁, W₂^π)`
sharing the same session confounder `c` (exact `0%` sensitivity to physical swaps). -/
theorem pure_shortcut_same_file_swap_zero_sensitivity
    {D dp ds r : ℕ} {α : Type*}
    (P Q : Matrix (Fin r) (Fin D) ℝ)
    (U_p : Matrix (Fin D) (Fin dp) ℝ) (U_s : Matrix (Fin D) (Fin ds) ℝ)
    (hPp : P * U_p = 0) (hQp : Q * U_p = 0)
    (z1 z2 z2_swap : Fin dp → ℝ) (c : Fin ds → ℝ) (ξ1 ξ2 : Fin D → ℝ)
    (ψ : (Fin r → ℝ) → (Fin r → ℝ) → α) :
    let W1 := U_p.mulVec z1 + U_s.mulVec c + ξ1
    let W2 := U_p.mulVec z2 + U_s.mulVec c + ξ2
    let W2_swap := U_p.mulVec z2_swap + U_s.mulVec c + ξ2
    P.mulVec W1 = P.mulVec (U_s.mulVec c + ξ1) ∧
    Q.mulVec W2 = Q.mulVec W2_swap ∧
    ψ (P.mulVec W1) (Q.mulVec W2) = ψ (P.mulVec W1) (Q.mulVec W2_swap) := by
  have hW1 : P.mulVec (U_p.mulVec z1 + U_s.mulVec c + ξ1) = P.mulVec (U_s.mulVec c + ξ1) := by
    rw [add_assoc, Matrix.mulVec_add, Matrix.mulVec_mulVec, hPp, Matrix.zero_mulVec, zero_add]
  have hW2 : Q.mulVec (U_p.mulVec z2 + U_s.mulVec c + ξ2) = Q.mulVec (U_s.mulVec c + ξ2) := by
    rw [add_assoc, Matrix.mulVec_add, Matrix.mulVec_mulVec, hQp, Matrix.zero_mulVec, zero_add]
  have hW2s : Q.mulVec (U_p.mulVec z2_swap + U_s.mulVec c + ξ2) = Q.mulVec (U_s.mulVec c + ξ2) := by
    rw [add_assoc, Matrix.mulVec_add, Matrix.mulVec_mulVec, hQp, Matrix.zero_mulVec, zero_add]
  have heq : Q.mulVec (U_p.mulVec z2 + U_s.mulVec c + ξ2) =
      Q.mulVec (U_p.mulVec z2_swap + U_s.mulVec c + ξ2) := hW2.trans hW2s.symm
  exact ⟨hW1, heq, congrArg (ψ _) heq⟩


/-! ## Section 2: Theorem 1b — Three-Part Deconfounded Physical Objective -/

/-- Per-window DC centering operator `P_{1⊥} w`. -/
noncomputable def centerVec {L : ℕ} (w : Fin L → ℝ) : Fin L → ℝ :=
  fun i => w i - (∑ j, w j) / (L : ℝ)

/-- Per-window canonical DC + power gauge projection `Π_gauge(w)`. -/
noncomputable def gaugeProj {L : ℕ} (w : Fin L → ℝ) : Fin L → ℝ :=
  fun i => centerVec w i / Real.sqrt (∑ j, (centerVec w j) ^ 2)

/-- **Theorem 5 (`gauge_projection_strips_dc_and_scale` — Thm 1b Part 1)**:
Per-window canonical gauge projection `Π_gauge` strips arbitrary positive AGC gain
`a > 0` and arbitrary static DC/LO offset `μ ∈ ℝ` identically. -/
theorem gauge_projection_strips_dc_and_scale {L : ℕ} (hL : 0 < L)
    (w : Fin L → ℝ) (a μ : ℝ) (ha : 0 < a) :
    centerVec (fun i => a * w i + μ) = (fun i => a * centerVec w i) ∧
    gaugeProj (fun i => a * w i + μ) = gaugeProj w := by
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hL)
  have hcenter : centerVec (fun i => a * w i + μ) = fun i => a * centerVec w i := by
    ext i
    unfold centerVec
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hLne]
    ring
  refine ⟨hcenter, ?_⟩
  ext i
  unfold gaugeProj
  rw [hcenter]
  have hsq : (∑ j : Fin L, (a * centerVec w j) ^ 2) = a ^ 2 * ∑ j : Fin L, (centerVec w j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq (le_of_lt ha)]
  field_simp [ne_of_gt ha]

/-- **Theorem 6 (`within_session_permutation_annihilates_nuisance_cov` — Thm 1b Part 2)**:
Subtracting the within-capture permuted negative cross-covariance `Σ₁₂^π = U_s Σ_s U_sᵀ`
from the true cross-covariance `Σ₁₂ = U_p Σ_Z U_pᵀ + U_s Σ_s U_sᵀ` annihilates the
spurious session covariance identically, giving exact zero signal for any pure-shortcut
encoder (`P * U_p = 0`). -/
theorem within_session_permutation_annihilates_nuisance_cov
    {D dp ds r : ℕ}
    (U_p : Matrix (Fin D) (Fin dp) ℝ) (U_s : Matrix (Fin D) (Fin ds) ℝ)
    (S_Z : Matrix (Fin dp) (Fin dp) ℝ) (S_s : Matrix (Fin ds) (Fin ds) ℝ)
    (P Q : Matrix (Fin r) (Fin D) ℝ) :
    let S_true := U_p * S_Z * U_pᵀ + U_s * S_s * U_sᵀ
    let S_perm := U_s * S_s * U_sᵀ
    S_true - S_perm = U_p * S_Z * U_pᵀ ∧
    (P * U_p = 0 → P * (S_true - S_perm) * Qᵀ = 0) := by
  have hsub : (U_p * S_Z * U_pᵀ + U_s * S_s * U_sᵀ) - U_s * S_s * U_sᵀ = U_p * S_Z * U_pᵀ :=
    add_sub_cancel_right _ _
  refine ⟨hsub, fun hPp => ?_⟩
  rw [hsub]
  calc
    P * (U_p * S_Z * U_pᵀ) * Qᵀ = (P * U_p) * S_Z * U_pᵀ * Qᵀ := by simp [Matrix.mul_assoc]
    _ = 0 := by rw [hPp]; simp

/-- **Theorem 7 (`within_session_nuisance_leakage_strictly_hurts_corr` — Thm 1b Part 2)**:
In within-session conditional InfoNCE / CCA with observation noise `σ_ξ > 0`, any
nonzero encoder weight energy (`q_s > 0` or `q_s' > 0`) on the spurious subspace
strictly inflates conditional variance without increasing conditional cross-covariance,
strictly decreasing the conditional squared correlation `r_cond²`. -/
theorem within_session_nuisance_leakage_strictly_hurts_corr
    (c12 vp1 vp2 σ_ξ q_s q_s' : ℝ)
    (hc : c12 ≠ 0) (hv1 : 0 < vp1) (hv2 : 0 < vp2) (hσ : 0 < σ_ξ)
    (hq : 0 ≤ q_s) (hq' : 0 ≤ q_s') (hne : 0 < q_s ∨ 0 < q_s') :
    c12 ^ 2 / ((vp1 + σ_ξ ^ 2 * q_s) * (vp2 + σ_ξ ^ 2 * q_s')) <
      c12 ^ 2 / (vp1 * vp2) := by
  have hc2 : 0 < c12 ^ 2 := sq_pos_of_ne_zero hc
  have hσ2 : 0 < σ_ξ ^ 2 := sq_pos_of_pos hσ
  have hd0 : 0 < vp1 * vp2 := mul_pos hv1 hv2
  have hd_gt : vp1 * vp2 < (vp1 + σ_ξ ^ 2 * q_s) * (vp2 + σ_ξ ^ 2 * q_s') := by
    rcases hne with hpos | hpos'
    · have h1 : vp1 < vp1 + σ_ξ ^ 2 * q_s := by nlinarith
      have h2 : vp2 ≤ vp2 + σ_ξ ^ 2 * q_s' := by nlinarith
      nlinarith
    · have h1 : vp1 ≤ vp1 + σ_ξ ^ 2 * q_s := by nlinarith
      have h2 : vp2 < vp2 + σ_ξ ^ 2 * q_s' := by nlinarith
      nlinarith
  exact div_lt_div_of_pos_left hc2 hd0 hd_gt

/-- **Theorem 8 (`action_diversity_annihilates_nuisance_leakage` — Thm 1b Part 3)**:
Even in the zero-noise limit (`σ_ξ = 0`), under invertible physical block `G_p` and
conjugate operators `M_hat a = G_p M a G_p⁻¹`, action diversity
`⋂_a ker(M a - I) = {0}` forces every nuisance leakage matrix `G_s` achieving zero
action-prediction residual (`∀ a, (M_hat a - 1) * G_s = 0`) to vanish identically (`G_s = 0`). -/
theorem action_diversity_annihilates_nuisance_leakage
    {dp ds : ℕ} {A : Type*}
    (M : A → Matrix (Fin dp) (Fin dp) ℝ)
    (G_p G_p_inv : Matrix (Fin dp) (Fin dp) ℝ)
    (h_inv_l : G_p_inv * G_p = 1) (h_inv_r : G_p * G_p_inv = 1)
    (h_div : ∀ u : Fin dp → ℝ, (∀ a : A, (M a - 1).mulVec u = 0) → u = 0)
    (G_s : Matrix (Fin dp) (Fin ds) ℝ)
    (h_res : ∀ a : A, (G_p * M a * G_p_inv - 1) * G_s = 0) :
    G_s = 0 := by
  ext i j
  let u : Fin dp → ℝ := (G_p_inv * G_s).mulVec (Pi.single j 1)
  have hu : u = 0 := by
    apply h_div
    intro a
    have hmat : (M a - 1) * (G_p_inv * G_s) = 0 := by
      have hstep : G_p_inv * ((G_p * M a * G_p_inv - 1) * G_s) = 0 := by
        rw [h_res a, Matrix.mul_zero]
      have hrewrite : G_p_inv * ((G_p * M a * G_p_inv - 1) * G_s) = (M a - 1) * (G_p_inv * G_s) := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]
        have h1 : G_p_inv * (G_p * M a * G_p_inv * G_s) = M a * (G_p_inv * G_s) := by
          calc
            G_p_inv * (G_p * M a * G_p_inv * G_s)
                = (G_p_inv * G_p) * M a * (G_p_inv * G_s) := by simp [Matrix.mul_assoc]
            _ = M a * (G_p_inv * G_s) := by rw [h_inv_l, Matrix.one_mul]
        rw [h1, Matrix.sub_mul, Matrix.one_mul]
      rw [← hrewrite]
      exact hstep
    calc
      (M a - 1).mulVec u = ((M a - 1) * (G_p_inv * G_s)).mulVec (Pi.single j 1) := by
        rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmat, Matrix.zero_mulVec]
  have hGs_col : G_s.mulVec (Pi.single j 1) = 0 := by
    calc
      G_s.mulVec (Pi.single j 1)
          = ((1 : Matrix (Fin dp) (Fin dp) ℝ) * G_s).mulVec (Pi.single j 1) := by rw [Matrix.one_mul]
      _ = (G_p * (G_p_inv * G_s)).mulVec (Pi.single j 1) := by rw [← h_inv_r, Matrix.mul_assoc]
      _ = G_p.mulVec u := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hu, Matrix.mulVec_zero]
  have hcomp := congrFun hGs_col i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hcomp

/-- **Theorem 9 (`action_operator_conjugacy_and_swap_gap` — Thm 1b Part 4)**:
Conjugate learned operators `M_hat a = G_p M a G_p⁻¹` preserve action composition
identically (`M_hat a₂ * M_hat a₁ = G_p (M a₂ M a₁) G_p⁻¹`), and for any nonzero
predicted physical state `u ≠ 0` with matched error energy `E_err` and uncorrelated
same-file swap energy `‖u‖² + E_err`, the same-file swap squared-residual gap equals
`2 * ‖u‖² > 0`. -/
theorem action_operator_conjugacy_and_swap_gap
    {dp : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M1 M2 G_p G_p_inv : Matrix (Fin dp) (Fin dp) ℝ)
    (h_inv_l : G_p_inv * G_p = 1)
    (u : E) (E_err : ℝ) (hu : u ≠ 0) :
    (G_p * M2 * G_p_inv) * (G_p * M1 * G_p_inv) = G_p * (M2 * M1) * G_p_inv ∧
    (‖u‖ ^ 2 + (‖u‖ ^ 2 + E_err)) - E_err = 2 * ‖u‖ ^ 2 ∧
    0 < 2 * ‖u‖ ^ 2 := by
  have hcomp : (G_p * M2 * G_p_inv) * (G_p * M1 * G_p_inv) = G_p * (M2 * M1) * G_p_inv := by
    calc
      (G_p * M2 * G_p_inv) * (G_p * M1 * G_p_inv)
          = G_p * M2 * (G_p_inv * G_p) * M1 * G_p_inv := by simp [Matrix.mul_assoc]
      _ = G_p * (M2 * M1) * G_p_inv := by rw [h_inv_l]; simp [Matrix.mul_assoc]
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  exact ⟨hcomp, by ring, by positivity⟩


/-! ## Section 3: Theorem 2 — Exact 2x2 Factorial Three-Way Adaptation Decomposition -/

/-- Orthogonal 5-block adaptation parameters `(c_b, v_b)` for `(op-eq, op-neq, dev, pkt, int)`. -/
structure FactorialBlocks where
  c_oe : ℝ
  v_oe : ℝ
  c_on : ℝ
  v_on : ℝ
  c_dv : ℝ
  v_dv : ℝ
  c_pk : ℝ
  v_pk : ℝ
  c_in : ℝ
  v_in : ℝ

namespace FactorialBlocks

def g_oe (b : FactorialBlocks) : ℝ := b.c_oe - b.v_oe
def g_on (b : FactorialBlocks) : ℝ := b.c_on - b.v_on
def g_dv (b : FactorialBlocks) : ℝ := b.c_dv - b.v_dv
def g_pk (b : FactorialBlocks) : ℝ := b.c_pk - b.v_pk
def g_in (b : FactorialBlocks) : ℝ := b.c_in - b.v_in

def G_XD (b : FactorialBlocks) : ℝ := b.g_oe + b.g_on + b.g_dv + b.g_pk + b.g_in
def G_XpD (b : FactorialBlocks) : ℝ := b.g_oe + b.g_on + b.g_dv - b.v_pk - b.v_in
def G_XDp (b : FactorialBlocks) : ℝ := b.g_oe + b.g_on - b.v_dv + b.g_pk - b.v_in
def G_XpDp (b : FactorialBlocks) : ℝ := b.g_oe + b.g_on - b.v_dv - b.v_pk - b.v_in
def G_gauge (b : FactorialBlocks) : ℝ := b.g_oe - b.v_on - b.v_dv - b.v_pk - b.v_in

end FactorialBlocks

/-- **Theorem 10 (`factorial_two_by_two_contrast_recovery` — Thm 2 Parts 1–2)**:
Across the `2 × 2` factorial matrix `(X/X') × (D/D')` plus Haar-averaged gauge probe
`(g · X', D')`, all quadratic variance penalties `v_b` cancel identically in the five
observable contrasts, recovering `(c_in, c_pk, c_pk + c_in, c_dv, c_on)` exactly and
bijectively reconstructing all four factorial cells. -/
theorem factorial_two_by_two_contrast_recovery (b : FactorialBlocks) :
    let d_int := (b.G_XD - b.G_XpD) - (b.G_XDp - b.G_XpDp)
    let d_pkt := b.G_XDp - b.G_XpDp
    let d_mem := b.G_XD - b.G_XpD
    let d_dev := b.G_XpD - b.G_XpDp
    let d_bias := b.G_XpDp - b.G_gauge
    d_int = b.c_in ∧
    d_pkt = b.c_pk ∧
    d_mem = b.c_pk + b.c_in ∧
    d_dev = b.c_dv ∧
    d_bias = b.c_on ∧
    b.G_XD = b.G_XpDp + d_dev + d_pkt + d_int ∧
    b.G_XpD = b.G_XpDp + d_dev ∧
    b.G_XDp = b.G_XpDp + d_pkt := by
  dsimp only [FactorialBlocks.G_XD, FactorialBlocks.G_XpD, FactorialBlocks.G_XDp,
    FactorialBlocks.G_XpDp, FactorialBlocks.G_gauge, FactorialBlocks.g_oe,
    FactorialBlocks.g_on, FactorialBlocks.g_dv, FactorialBlocks.g_pk, FactorialBlocks.g_in]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Orthogonal `4 × 4` Walsh–Hadamard `2 × 2` ANOVA matrix `H₄`. -/
noncomputable def walshH4 : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![(1 / 2 : ℝ),  (1 / 2 : ℝ),  (1 / 2 : ℝ),  (1 / 2 : ℝ)],
    ![(1 / 2 : ℝ), -(1 / 2 : ℝ),  (1 / 2 : ℝ), -(1 / 2 : ℝ)],
    ![(1 / 2 : ℝ),  (1 / 2 : ℝ), -(1 / 2 : ℝ), -(1 / 2 : ℝ)],
    ![(1 / 2 : ℝ), -(1 / 2 : ℝ), -(1 / 2 : ℝ),  (1 / 2 : ℝ)]]

/-- **Theorem 11 (`factorial_walsh_hadamard_parseval` — Thm 2 Part 3)**:
`H₄ᵀ H₄ = I₄`, the `2 × 2` Walsh–Hadamard ANOVA obeys the exact Parseval energy
identity `∑ G² = μ² + α_pkt² + α_dev² + α_int²`, and when `c_in = 0` the interaction
effect vanishes while the main effects equal `c_pk` and `c_dv`. -/
theorem factorial_walsh_hadamard_parseval (g00 g10 g01 g11 : ℝ) (b : FactorialBlocks) :
    let μ := (g00 + g10 + g01 + g11) / 2
    let α_p := (g00 - g10 + g01 - g11) / 2
    let α_d := (g00 + g10 - g01 - g11) / 2
    let α_i := (g00 - g10 - g01 + g11) / 2
    walshH4ᵀ * walshH4 = 1 ∧
    g00 ^ 2 + g10 ^ 2 + g01 ^ 2 + g11 ^ 2 = μ ^ 2 + α_p ^ 2 + α_d ^ 2 + α_i ^ 2 ∧
    (b.c_in = 0 →
      (b.G_XD - b.G_XpD - b.G_XDp + b.G_XpDp) / 2 = 0 ∧
      (b.G_XD - b.G_XpD + b.G_XDp - b.G_XpDp) / 2 = b.c_pk ∧
      (b.G_XD + b.G_XpD - b.G_XDp - b.G_XpDp) / 2 = b.c_dv) := by
  have horth : walshH4ᵀ * walshH4 = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [walshH4] <;> norm_num
  refine ⟨horth, by ring, ?_⟩
  intro hcin
  dsimp only [FactorialBlocks.G_XD, FactorialBlocks.G_XpD, FactorialBlocks.G_XDp,
    FactorialBlocks.G_XpDp, FactorialBlocks.g_oe, FactorialBlocks.g_on,
    FactorialBlocks.g_dv, FactorialBlocks.g_pk, FactorialBlocks.g_in]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Theorem 12 (`pure_memorization_and_calibration_signatures` — Thm 2 Part 4)**:
Exact testable inequality signatures separating Pure Packet Memorization
(gain only on seen packet, negative on unseen packets, zero device contrast)
from Pure Device Calibration (equal positive gain on calibrated device, negative
on unseen device, zero memorization contrast). -/
theorem pure_memorization_and_calibration_signatures (b : FactorialBlocks) :
    (b.c_oe = 0 → b.v_oe = 0 → b.c_on = 0 → b.v_on = 0 → b.c_dv = 0 → b.v_dv = 0 →
      0 < b.g_pk + b.g_in → 0 < b.v_pk + b.v_in →
      0 < b.G_XD ∧ b.G_XpD < 0 ∧ b.G_XpDp < 0 ∧
      b.G_XpD - b.G_XpDp = 0 ∧ 0 < b.G_XD - b.G_XpD ∧ b.G_gauge < 0) ∧
    (b.c_oe = 0 → b.v_oe = 0 → b.c_on = 0 → b.v_on = 0 →
      b.c_pk = 0 → b.v_pk = 0 → b.c_in = 0 → b.v_in = 0 →
      0 < b.g_dv → 0 < b.v_dv →
      b.G_XD = b.G_XpD ∧ 0 < b.G_XpD ∧ b.G_XDp = b.G_XpDp ∧ b.G_XpDp < 0 ∧
      b.G_XD - b.G_XpD = 0 ∧ 0 < b.G_XpD - b.G_XpDp ∧ b.G_gauge < 0) := by
  dsimp only [FactorialBlocks.G_XD, FactorialBlocks.G_XpD, FactorialBlocks.G_XDp,
    FactorialBlocks.G_XpDp, FactorialBlocks.G_gauge, FactorialBlocks.g_oe,
    FactorialBlocks.g_on, FactorialBlocks.g_dv, FactorialBlocks.g_pk, FactorialBlocks.g_in]
  constructor
  · intro h1 h2 h3 h4 h5 h6 hfit hpen
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · intro h1 h2 h3 h4 h5 h6 h7 h8 hfit hpen
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **Theorem 13 (`equivariant_operator_necessary_and_sufficient` — Thm 2 Part 4)**:
Observing `G_gauge > 0` certifies genuine equivariant operator learning (`g_oe > 0`);
conversely if `g_oe = 0`, then `G_gauge ≤ 0` unconditionally even when non-equivariant
dataset-prior bias yields strictly positive `G_XpDp > 0`. -/
theorem equivariant_operator_necessary_and_sufficient (b : FactorialBlocks)
    (hv_on : 0 ≤ b.v_on) (hv_dv : 0 ≤ b.v_dv) (hv_pk : 0 ≤ b.v_pk) (hv_in : 0 ≤ b.v_in) :
    (0 < b.G_gauge → b.G_gauge ≤ b.g_oe ∧ 0 < b.g_oe) ∧
    (b.g_oe = 0 → b.G_gauge ≤ 0) ∧
    (b.g_oe = 0 → b.v_dv = 0 → b.v_pk = 0 → b.v_in = 0 → 0 < b.v_on → b.v_on < b.c_on →
      0 < b.G_XpDp ∧ b.G_gauge < 0 ∧ 0 < b.G_XpDp - b.G_gauge) := by
  dsimp only [FactorialBlocks.G_XpDp, FactorialBlocks.G_gauge, FactorialBlocks.g_oe,
    FactorialBlocks.g_on] at *
  refine ⟨fun h => ⟨by linarith, by linarith⟩, fun h0 => by linarith, ?_⟩
  intro h1 h2 h3 h4 h5 h6
  exact ⟨by linarith, by linarith, by linarith⟩


/-! ## Section 4: Theorem 3 — Safe Feedback Transfer Cone under Nonparametric Distortion -/

/-- Exact worst-case absolute-risk objective `R_wc(w)` from Theorem 3b-I. -/
noncomputable def worstCaseAbsRisk
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (O_adj : F →ₗ[ℝ] E) (v : E) (R B_mis L_new σ : ℝ) (w : F) : ℝ :=
  (R * ‖O_adj w - v‖ + (‖w‖ + L_new) * B_mis) ^ 2 + σ ^ 2 * ‖w‖ ^ 2

/-- **Theorem 14 (`misspecified_linear_risk_identity_and_wc_bound` — Thm 3)**:
In arbitrary real Hilbert spaces `E, F` with adjoint calibration pair `(O, O_adj)`,
the linear feedback error decomposes exactly as `⟪O_adj w - v, θ⟫ + ⟪w, δ⟫ - b`,
its conditional MSE is tightly bounded above by `worstCaseAbsRisk`, and there exists
an admissible worst-case triple `(θ, δ, b)` attaining exact equality. -/
theorem misspecified_linear_risk_identity_and_wc_bound
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (O : E →ₗ[ℝ] F) (O_adj : F →ₗ[ℝ] E)
    (h_adj : ∀ (w : F) (x : E), ⟪O_adj w, x⟫ = ⟪w, O x⟫)
    (v : E) (w : F) (R B_mis L_new σ : ℝ)
    (hR : 0 ≤ R) (hB : 0 ≤ B_mis) (hL : 0 ≤ L_new) :
    (∀ (θ : E) (δ : F) (b : ℝ),
      ⟪w, O θ + δ⟫ - (⟪v, θ⟫ + b) = ⟪O_adj w - v, θ⟫ + ⟪w, δ⟫ - b) ∧
    (∀ (θ : E) (δ : F) (b : ℝ), ‖θ‖ ≤ R → ‖δ‖ ≤ B_mis → |b| ≤ L_new * B_mis →
      (⟪w, O θ + δ⟫ - (⟪v, θ⟫ + b)) ^ 2 + σ ^ 2 * ‖w‖ ^ 2 ≤
        worstCaseAbsRisk O_adj v R B_mis L_new σ w) ∧
    (∃ (θ : E) (δ : F) (b : ℝ), ‖θ‖ ≤ R ∧ ‖δ‖ ≤ B_mis ∧ |b| ≤ L_new * B_mis ∧
      (⟪w, O θ + δ⟫ - (⟪v, θ⟫ + b)) ^ 2 + σ ^ 2 * ‖w‖ ^ 2 =
        worstCaseAbsRisk O_adj v R B_mis L_new σ w) := by
  have hid : ∀ (θ : E) (δ : F) (b : ℝ),
      ⟪w, O θ + δ⟫ - (⟪v, θ⟫ + b) = ⟪O_adj w - v, θ⟫ + ⟪w, δ⟫ - b := by
    intro θ δ b
    rw [inner_add_right, inner_sub_left, h_adj w θ]
    ring
  refine ⟨hid, ?_, ?_⟩
  · intro θ δ b hθ hδ hb
    rw [hid θ δ b]
    unfold worstCaseAbsRisk
    have h1 : |⟪O_adj w - v, θ⟫| ≤ R * ‖O_adj w - v‖ := by
      calc
        |⟪O_adj w - v, θ⟫| ≤ ‖O_adj w - v‖ * ‖θ‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖O_adj w - v‖ * R := mul_le_mul_of_nonneg_left hθ (norm_nonneg _)
        _ = R * ‖O_adj w - v‖ := mul_comm _ _
    have h2 : |⟪w, δ⟫| ≤ ‖w‖ * B_mis := by
      calc
        |⟪w, δ⟫| ≤ ‖w‖ * ‖δ‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖w‖ * B_mis := mul_le_mul_of_nonneg_left hδ (norm_nonneg _)
    have habs : |⟪O_adj w - v, θ⟫ + ⟪w, δ⟫ - b| ≤
        R * ‖O_adj w - v‖ + (‖w‖ + L_new) * B_mis := by
      have htri1 := abs_sub (⟪O_adj w - v, θ⟫ + ⟪w, δ⟫) b
      have htri2 := abs_add_le (⟪O_adj w - v, θ⟫) (⟪w, δ⟫)
      linarith
    have hsq : (⟪O_adj w - v, θ⟫ + ⟪w, δ⟫ - b) ^ 2 ≤
        (R * ‖O_adj w - v‖ + (‖w‖ + L_new) * B_mis) ^ 2 := by
      rw [← sq_abs (⟪O_adj w - v, θ⟫ + ⟪w, δ⟫ - b)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    linarith
  · classical
    let rvec := O_adj w - v
    let θ : E := if rvec = 0 then 0 else (R / ‖rvec‖) • rvec
    let δ : F := if w = 0 then 0 else (B_mis / ‖w‖) • w
    let b : ℝ := -(L_new * B_mis)
    refine ⟨θ, δ, b, ?_, ?_, ?_, ?_⟩
    · dsimp only [θ]
      split_ifs with hr
      · simpa using hR
      · have hrp : 0 < ‖rvec‖ := norm_pos_iff.mpr hr
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR (le_of_lt hrp))]
        field_simp [ne_of_gt hrp]
        rfl
    · dsimp only [δ]
      split_ifs with hw
      · simpa using hB
      · have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hB (le_of_lt hwp))]
        field_simp [ne_of_gt hwp]
        rfl
    · dsimp only [b]
      rw [abs_neg, abs_of_nonneg (mul_nonneg hL hB)]
    · rw [hid θ δ b]
      unfold worstCaseAbsRisk
      have ht1 : ⟪rvec, θ⟫ = R * ‖rvec‖ := by
        dsimp only [θ]
        split_ifs with hr
        · simp [hr]
        · have hrp : 0 < ‖rvec‖ := norm_pos_iff.mpr hr
          rw [inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [ne_of_gt hrp]
      have ht2 : ⟪w, δ⟫ = ‖w‖ * B_mis := by
        dsimp only [δ]
        split_ifs with hw
        · simp [hw]
        · have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw
          rw [inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [ne_of_gt hwp]
      change (⟪rvec, θ⟫ + ⟪w, δ⟫ - -(L_new * B_mis)) ^ 2 + σ ^ 2 * ‖w‖ ^ 2 =
        (R * ‖rvec‖ + (‖w‖ + L_new) * B_mis) ^ 2 + σ ^ 2 * ‖w‖ ^ 2
      rw [ht1, ht2]
      ring

/-- **Theorem 15 (`naive_ls_ill_conditioned_blowup_witness` — Thm 3a)**:
On a unit singular mode `O_adj u = s_min • v` (`s_min > 0`), the unbiased pseudoinverse
estimator `w_ls = (1 / s_min) • u` amplifies unmodeled distortion as `‖w_ls‖ = 1 / s_min`,
suffers risk `(B_mis² + σ²) / s_min²` at `θ = 0`, and causes strict worst-case negative
transfer over `0-feedback` whenever `s_min < B_mis / R`. -/
theorem naive_ls_ill_conditioned_blowup_witness
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (O : E →ₗ[ℝ] F) (O_adj : F →ₗ[ℝ] E)
    (v : E) (u : F) (s_min R B_mis L_new σ : ℝ)
    (hv : ‖v‖ = 1) (hu : ‖u‖ = 1)
    (hs : 0 < s_min) (hR : 0 < R) (hB : 0 ≤ B_mis) (hL : 0 ≤ L_new)
    (h_sing : O_adj u = s_min • v) :
    let w_ls : F := (1 / s_min) • u
    O_adj w_ls = v ∧
    ‖w_ls‖ = 1 / s_min ∧
    (⟪w_ls, O 0 + B_mis • u⟫ - 0) ^ 2 + σ ^ 2 * ‖w_ls‖ ^ 2 =
      (B_mis ^ 2 + σ ^ 2) / s_min ^ 2 ∧
    (s_min < B_mis / R →
      worstCaseAbsRisk O_adj v R B_mis L_new σ 0 <
        worstCaseAbsRisk O_adj v R B_mis L_new σ w_ls) := by
  intro w_ls
  have h_unb : O_adj w_ls = v := by
    dsimp only [w_ls]
    rw [map_smul, h_sing, smul_smul]
    have h1 : (1 / s_min) * s_min = 1 := by field_simp [ne_of_gt hs]
    rw [h1, one_smul]
  have h_nrm : ‖w_ls‖ = 1 / s_min := by
    dsimp only [w_ls]
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hs)]
  have h_blow : (⟪w_ls, O 0 + B_mis • u⟫ - 0) ^ 2 + σ ^ 2 * ‖w_ls‖ ^ 2 =
      (B_mis ^ 2 + σ ^ 2) / s_min ^ 2 := by
    rw [map_zero, zero_add, h_nrm]
    dsimp only [w_ls]
    rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hu]
    simp only [conj_trivial]
    field_simp [ne_of_gt hs]
    ring
  refine ⟨h_unb, h_nrm, h_blow, ?_⟩
  intro hlt
  unfold worstCaseAbsRisk
  rw [map_zero, zero_sub, norm_neg, norm_zero, hv, h_unb, sub_self, norm_zero, h_nrm]
  have hBR : R < B_mis / s_min := (lt_div_iff₀ hs).mpr (by
    have hmul := (lt_div_iff₀ hR).mp hlt
    linarith)
  have hf_lt : R * 1 + (0 + L_new) * B_mis < R * 0 + (1 / s_min + L_new) * B_mis := by
    have : (1 / s_min) * B_mis = B_mis / s_min := by ring
    linarith
  have hf0_nonneg : 0 ≤ R * 1 + (0 + L_new) * B_mis := by nlinarith
  have hsq_lt : (R * 1 + (0 + L_new) * B_mis) ^ 2 < (R * 0 + (1 / s_min + L_new) * B_mis) ^ 2 :=
    pow_lt_pow_left₀ hf_lt hf0_nonneg (by norm_num)
  have hnoise_nonneg : 0 ≤ σ ^ 2 * (1 / s_min) ^ 2 := by positivity
  linarith

/-- **Theorem 16 (`minimax_abs_cone_fallback_outside` — Thm 3b-I Necessity & Fallback Safety)**:
Whenever target `v ≠ 0` lies outside the Misspecification-Safe Transfer Cone
(`‖O v‖ ≤ (B_mis / R) * ‖v‖`), EVERY linear estimator `w` has worst-case absolute
risk at least `R_wc(0) + σ² ‖w‖² ≥ R_wc(0)`, so the zero-feedback fallback `w* = 0`
is minimax-optimal with exact zero negative transfer. -/
theorem minimax_abs_cone_fallback_outside
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (O : E →ₗ[ℝ] F) (O_adj : F →ₗ[ℝ] E)
    (h_adj : ∀ (w : F) (x : E), ⟪O_adj w, x⟫ = ⟪w, O x⟫)
    (v : E) (R B_mis L_new σ : ℝ)
    (hR : 0 < R) (hB : 0 ≤ B_mis) (hL : 0 ≤ L_new) (hv : v ≠ 0)
    (hout : ‖O v‖ ≤ (B_mis / R) * ‖v‖) (w : F) :
    R * ‖v‖ + L_new * B_mis ≤ R * ‖O_adj w - v‖ + (‖w‖ + L_new) * B_mis ∧
    worstCaseAbsRisk O_adj v R B_mis L_new σ 0 + σ ^ 2 * ‖w‖ ^ 2 ≤
      worstCaseAbsRisk O_adj v R B_mis L_new σ w := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h1 : ‖v‖ ^ 2 - ⟪O v, w⟫ ≤ ‖v‖ * ‖O_adj w - v‖ := by
    have hinner : ⟪v, v - O_adj w⟫ = ‖v‖ ^ 2 - ⟪O v, w⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm (O_adj w) v,
        h_adj w v, real_inner_comm (O v) w]
    have hcs := real_inner_le_norm v (v - O_adj w)
    rw [norm_sub_rev] at hcs
    linarith
  have h2 : ⟪O v, w⟫ ≤ ‖O v‖ * ‖w‖ := real_inner_le_norm (O v) w
  have h3 : R * ‖O v‖ ≤ B_mis * ‖v‖ := by
    have := mul_le_mul_of_nonneg_left hout (le_of_lt hR)
    have hsimp : R * ((B_mis / R) * ‖v‖) = B_mis * ‖v‖ := by field_simp [ne_of_gt hR]
    linarith
  have hlin_scaled : ‖v‖ * (R * ‖v‖ + L_new * B_mis) ≤
      ‖v‖ * (R * ‖O_adj w - v‖ + (‖w‖ + L_new) * B_mis) := by
    have hw_nn : 0 ≤ ‖w‖ := norm_nonneg w
    nlinarith
  have hlin : R * ‖v‖ + L_new * B_mis ≤ R * ‖O_adj w - v‖ + (‖w‖ + L_new) * B_mis :=
    le_of_mul_le_mul_left hlin_scaled hv_pos
  refine ⟨hlin, ?_⟩
  unfold worstCaseAbsRisk
  rw [map_zero, zero_sub, norm_neg, norm_zero]
  have hf0_nn : 0 ≤ R * ‖v‖ + (0 + L_new) * B_mis := by nlinarith [norm_nonneg v]
  have hsq : (R * ‖v‖ + (0 + L_new) * B_mis) ^ 2 ≤
      (R * ‖O_adj w - v‖ + (‖w‖ + L_new) * B_mis) ^ 2 := by
    apply pow_le_pow_left₀ hf0_nn _ 2
    linarith
  nlinarith

/-- **Theorem 17 (`minimax_abs_cone_strict_gain_inside` — Thm 3b-I Sufficiency & Constructive Witness)**:
Whenever target `v ≠ 0` lies strictly inside the Misspecification-Safe Transfer Cone
(`‖O v‖ > (B_mis / R) * ‖v‖`), there exists an explicit linear feedback vector
`w = t • ((1 / ‖O v‖) • O v)` strictly beating `0-feedback` in BOTH the linear cone
criterion and the exact worst-case absolute risk `worstCaseAbsRisk`. -/
theorem minimax_abs_cone_strict_gain_inside
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (O : E →ₗ[ℝ] F) (O_adj : F →ₗ[ℝ] E)
    (h_adj : ∀ (w : F) (x : E), ⟪O_adj w, x⟫ = ⟪w, O x⟫)
    (v : E) (R B_mis L_new σ : ℝ)
    (hR : 0 < R) (hB : 0 ≤ B_mis) (hL : 0 ≤ L_new) (hv : v ≠ 0)
    (hin : (B_mis / R) * ‖v‖ < ‖O v‖) :
    ∃ w : F,
      R * ‖O_adj w - v‖ + B_mis * ‖w‖ < R * ‖v‖ ∧
      worstCaseAbsRisk O_adj v R B_mis L_new σ w <
        worstCaseAbsRisk O_adj v R B_mis L_new σ 0 := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hb_pos : 0 < ‖O v‖ := by
    have : 0 ≤ (B_mis / R) * ‖v‖ := by positivity
    linarith
  let a : ℝ := ‖v‖
  let b : ℝ := ‖O v‖
  have ha_pos : 0 < a := hv_pos
  have hb_pos' : 0 < b := hb_pos
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  have hb_ne : b ≠ 0 := ne_of_gt hb_pos'
  let uhat : F := (1 / b) • O v
  have huhat_norm : ‖uhat‖ = 1 := by
    dsimp only [uhat]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hb_pos')]
    change (1 / b) * b = 1
    field_simp [hb_ne]
  let c : ℝ := ‖O_adj uhat‖
  have hinner_uv : ⟪O_adj uhat, v⟫ = b := by
    dsimp only [uhat]
    rw [h_adj, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    change (1 / b) * b ^ 2 = b
    field_simp [hb_ne]
  have hb_le_ac : b ≤ a * c := by
    have hcs := real_inner_le_norm (O_adj uhat) v
    rw [hinner_uv] at hcs
    linarith
  have hc_pos : 0 < c := by
    by_contra hle
    push Not at hle
    have hc0 : c = 0 := le_antisymm hle (norm_nonneg _)
    rw [hc0, mul_zero] at hb_le_ac
    linarith
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  let Δ : ℝ := R * b / a - B_mis
  have hΔ_pos : 0 < Δ := by
    dsimp only [Δ, a, b]
    have hRb : B_mis * ‖v‖ < R * ‖O v‖ := by
      have := mul_lt_mul_of_pos_left hin hR
      have hsimp : R * ((B_mis / R) * ‖v‖) = B_mis * ‖v‖ := by field_simp [ne_of_gt hR]
      linarith
    have : B_mis < R * ‖O v‖ / ‖v‖ := (lt_div_iff₀ hv_pos).mpr hRb
    linarith
  let f0 : ℝ := R * a + L_new * B_mis
  have hf0_pos : 0 < f0 := by dsimp only [f0, a]; nlinarith
  let denom : ℝ := Δ ^ 2 / 4 + σ ^ 2
  have hdenom_pos : 0 < denom := by dsimp only [denom]; positivity
  let t : ℝ := min (a * Δ / (R * c ^ 2)) (min (2 * f0 / Δ) (f0 * Δ / (2 * denom)))
  have ht_pos : 0 < t := by
    dsimp only [t]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have ht1 : t ≤ a * Δ / (R * c ^ 2) := min_le_left _ _
  have ht2 : t ≤ 2 * f0 / Δ := le_trans (min_le_right _ _) (min_le_left _ _)
  have ht3 : t ≤ f0 * Δ / (2 * denom) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hw_norm : ‖t • uhat‖ = t := by
    rw [norm_smul, huhat_norm, mul_one, Real.norm_eq_abs, abs_of_pos ht_pos]
  -- Exact global square-completion bound: ‖O_adj (t•uhat) - v‖ ≤ a - (b/a)t + (c²/(2a))t²
  have hquad_pos : 0 ≤ a - (b / a) * t + (c ^ 2 / (2 * a)) * t ^ 2 := by
    have hmul : 2 * a * (a - (b / a) * t + (c ^ 2 / (2 * a)) * t ^ 2) =
        (c * t - b / c) ^ 2 + (2 * a ^ 2 - b ^ 2 / c ^ 2) := by
      field_simp [ha_ne, hc_ne]
      ring
    have hbc : b ^ 2 / c ^ 2 ≤ a ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hc_pos)]
      have : b ^ 2 ≤ (a * c) ^ 2 := pow_le_pow_left₀ (le_of_lt hb_pos') hb_le_ac 2
      nlinarith
    have h2a_pos : 0 < 2 * a := by positivity
    nlinarith [sq_nonneg (c * t - b / c)]
  have hnorm_sq : ‖O_adj (t • uhat) - v‖ ^ 2 = a ^ 2 - 2 * b * t + c ^ 2 * t ^ 2 := by
    rw [map_smul, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
      inner_smul_left, hinner_uv]
    simp only [conj_trivial]
    dsimp only [a, c]
    ring
  have hnorm_le : ‖O_adj (t • uhat) - v‖ ≤ a - (b / a) * t + (c ^ 2 / (2 * a)) * t ^ 2 := by
    have hsq_le : ‖O_adj (t • uhat) - v‖ ^ 2 ≤ (a - (b / a) * t + (c ^ 2 / (2 * a)) * t ^ 2) ^ 2 := by
      rw [hnorm_sq]
      have hdiff : (a - (b / a) * t + (c ^ 2 / (2 * a)) * t ^ 2) ^ 2 -
          (a ^ 2 - 2 * b * t + c ^ 2 * t ^ 2) =
          (t / a) ^ 2 * (b - c ^ 2 * t / 2) ^ 2 := by
        field_simp [ha_ne]
        ring
      have hnn : 0 ≤ (t / a) ^ 2 * (b - c ^ 2 * t / 2) ^ 2 := by positivity
      linarith
    nlinarith [norm_nonneg (O_adj (t • uhat) - v)]
  have hquad_term : R * c ^ 2 / (2 * a) * t ^ 2 ≤ Δ / 2 * t := by
    have hmul : t * (R * c ^ 2) ≤ a * Δ := (le_div_iff₀ (by positivity)).mp ht1
    have hdiv : R * c ^ 2 / (2 * a) * t ≤ Δ / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hstep := mul_le_mul_of_nonneg_right hdiv (le_of_lt ht_pos)
    nlinarith
  have hlin_bound : R * ‖O_adj (t • uhat) - v‖ + B_mis * t ≤ R * a - Δ / 2 * t := by
    have hRmul := mul_le_mul_of_nonneg_left hnorm_le (le_of_lt hR)
    have hRexpand : R * (a - (b / a) * t + (c ^ 2 / (2 * a)) * t ^ 2) + B_mis * t =
        R * a - Δ * t + R * c ^ 2 / (2 * a) * t ^ 2 := by
      dsimp only [Δ]
      ring
    linarith only [hRmul, hRexpand, hquad_term]
  have hlin_strict : R * ‖O_adj (t • uhat) - v‖ + B_mis * ‖t • uhat‖ < R * ‖v‖ := by
    rw [hw_norm]
    have hdt : 0 < Δ / 2 * t := by positivity
    change R * ‖O_adj (t • uhat) - v‖ + B_mis * t < R * a
    linarith only [hlin_bound, hdt]
  refine ⟨t • uhat, hlin_strict, ?_⟩
  unfold worstCaseAbsRisk
  rw [map_zero, zero_sub, norm_neg, norm_zero, hw_norm]
  have hf_le : R * ‖O_adj (t • uhat) - v‖ + (t + L_new) * B_mis ≤ f0 - Δ / 2 * t := by
    have hf0_eq : f0 = R * a + L_new * B_mis := rfl
    linarith only [hlin_bound, hf0_eq]
  have hf_nn : 0 ≤ R * ‖O_adj (t • uhat) - v‖ + (t + L_new) * B_mis := by
    have h1 : 0 ≤ R * ‖O_adj (t • uhat) - v‖ := mul_nonneg (le_of_lt hR) (norm_nonneg _)
    have h2 : 0 ≤ (t + L_new) * B_mis := mul_nonneg (by linarith only [ht_pos, hL]) hB
    linarith only [h1, h2]
  have hf0_rhs_nn : 0 ≤ f0 - Δ / 2 * t := by
    have hmul : t * Δ ≤ 2 * f0 := (le_div_iff₀ hΔ_pos).mp ht2
    linarith only [hmul]
  have hsq_bound : (R * ‖O_adj (t • uhat) - v‖ + (t + L_new) * B_mis) ^ 2 ≤
      (f0 - Δ / 2 * t) ^ 2 := pow_le_pow_left₀ hf_nn hf_le 2
  have hdenom_mul : denom * t ≤ f0 * Δ / 2 := by
    have h2d : 0 < 2 * denom := by positivity
    have hmul : t * (2 * denom) ≤ f0 * Δ := (le_div_iff₀ h2d).mp ht3
    linarith only [hmul]
  have hstrict_quad : (f0 - Δ / 2 * t) ^ 2 + σ ^ 2 * t ^ 2 < f0 ^ 2 := by
    have hexp : (f0 - Δ / 2 * t) ^ 2 + σ ^ 2 * t ^ 2 = f0 ^ 2 - t * (f0 * Δ - denom * t) := by
      have hd_eq : denom = Δ ^ 2 / 4 + σ ^ 2 := rfl
      rw [hd_eq]
      ring
    have hfΔ_pos : 0 < f0 * Δ / 2 := by positivity
    have hgap : 0 < f0 * Δ - denom * t := by linarith only [hdenom_mul, hfΔ_pos]
    have hprod : 0 < t * (f0 * Δ - denom * t) := mul_pos ht_pos hgap
    linarith only [hexp, hprod]
  have hbase_eq : (R * ‖v‖ + (0 + L_new) * B_mis) ^ 2 + σ ^ 2 * 0 ^ 2 = f0 ^ 2 := by
    have hf0_eq : f0 = R * ‖v‖ + L_new * B_mis := rfl
    rw [hf0_eq]
    ring
  linarith only [hsq_bound, hstrict_quad, hbase_eq]

/-- **Theorem 18 (`prior_adversarial_cone_kkt_and_residual_gate` — Thm 3b-II, Prop 3c, Thm 3d)**:
Unified certification of:
1. Prior-averaged adversarial excess risk `E(w) = ⟪w, M w⟫ - 2⟪w, g⟫ + 2c‖w‖`:
   - Outside cone (`‖g‖ ≤ c`): `∀ w, 0 ≤ E(w)` (zero negative transfer via `w = 0`),
   - Inside cone (`‖g‖ > c`): `∃ w, E(w) < 0` strictly,
   - KKT optimality (`w_* ≠ 0`, `M w_* + (c/‖w_*‖)•w_* = g`): exact cancellation
     `E(w_*) = -⟪w_*, M w_*⟫ < 0`;
2. Pointwise-ball impossibility at `θ = 0`: every `w ≠ 0` suffers positive risk
   `(B_mis² + σ²) ‖w‖² > 0` under adversarial `‖δ‖ = B_mis` while `0-feedback` has risk `0`;
3. Residual misspecification gate `P_perp`: exact `θ_*`-invariance and in-span blind spot. -/
theorem prior_adversarial_cone_kkt_and_residual_gate
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (O : E →ₗ[ℝ] F) (M_ba P_perp : F →ₗ[ℝ] F) (g : F)
    (c B_mis σ : ℝ) (hc : 0 ≤ c) (hB : 0 ≤ B_mis)
    (hM_pos : ∀ w : F, w ≠ 0 → 0 < ⟪w, M_ba w⟫)
    (hP_orth : ∀ θ : E, P_perp (O θ) = 0) :
    let E_ba := fun w : F => ⟪w, M_ba w⟫ - 2 * ⟪w, g⟫ + 2 * c * ‖w‖
    (‖g‖ ≤ c → ∀ w : F, 0 ≤ E_ba w) ∧
    (c < ‖g‖ → ∃ w : F, E_ba w < 0) ∧
    (∀ w_star : F, w_star ≠ 0 →
      M_ba w_star + (c / ‖w_star‖) • w_star = g →
      E_ba w_star = -⟪w_star, M_ba w_star⟫ ∧ E_ba w_star < 0) ∧
    (0 < B_mis ^ 2 + σ ^ 2 → ∀ w : F, w ≠ 0 →
      ∃ δ : F, ‖δ‖ = B_mis ∧
        (⟪w, δ⟫) ^ 2 + σ ^ 2 * ‖w‖ ^ 2 = (B_mis ^ 2 + σ ^ 2) * ‖w‖ ^ 2 ∧
        0 < (⟪w, δ⟫) ^ 2 + σ ^ 2 * ‖w‖ ^ 2) ∧
    (∀ (θ θ_tilde : E) (δ ε : F),
      P_perp (O θ + δ + ε) = P_perp (δ + ε) ∧
      P_perp (O θ + O θ_tilde + ε) = P_perp ε) := by
  intro E_ba
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Outside cone
    intro hle w
    dsimp only [E_ba]
    have hM_nn : 0 ≤ ⟪w, M_ba w⟫ := by
      by_cases hw : w = 0
      · simp [hw]
      · exact le_of_lt (hM_pos w hw)
    have hcs : ⟪w, g⟫ ≤ ‖w‖ * ‖g‖ := real_inner_le_norm w g
    have hgw : ⟪w, g⟫ ≤ c * ‖w‖ := by nlinarith [norm_nonneg w]
    linarith
  · -- Inside cone: w = t • g with t = ‖g‖ * (‖g‖ - c) / ⟪g, M_ba g⟫ > 0
    intro hlt
    have hg_pos : 0 < ‖g‖ := lt_of_le_of_lt hc hlt
    have hg_ne : g ≠ 0 := norm_pos_iff.mp hg_pos
    have hMg_pos : 0 < ⟪g, M_ba g⟫ := hM_pos g hg_ne
    let t : ℝ := ‖g‖ * (‖g‖ - c) / ⟪g, M_ba g⟫
    have ht_pos : 0 < t := div_pos (mul_pos hg_pos (by linarith)) hMg_pos
    refine ⟨t • g, ?_⟩
    dsimp only [E_ba]
    rw [map_smul, inner_smul_left, inner_smul_right, inner_smul_left,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    simp only [conj_trivial]
    have hval : t * (t * ⟪g, M_ba g⟫) - 2 * (t * ‖g‖ ^ 2) + 2 * c * (t * ‖g‖) =
        -(‖g‖ * (‖g‖ - c)) ^ 2 / ⟪g, M_ba g⟫ := by
      dsimp only [t]
      field_simp [ne_of_gt hMg_pos]
      ring
    rw [hval]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos (mul_pos hg_pos (by linarith)))) hMg_pos
  · -- KKT cancellation
    intro w_star hw hkkt
    dsimp only [E_ba]
    have hw_pos : 0 < ‖w_star‖ := norm_pos_iff.mpr hw
    have hinner_g : ⟪w_star, g⟫ = ⟪w_star, M_ba w_star⟫ + c * ‖w_star‖ := by
      rw [← hkkt, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [ne_of_gt hw_pos]
    have heq : ⟪w_star, M_ba w_star⟫ - 2 * ⟪w_star, g⟫ + 2 * c * ‖w_star‖ =
        -⟪w_star, M_ba w_star⟫ := by linarith
    exact ⟨heq, by linarith [hM_pos w_star hw]⟩
  · -- Pointwise-ball impossibility at θ = 0
    intro hpos w hw
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    refine ⟨(B_mis / ‖w‖) • w, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hB (le_of_lt hw_pos))]
      field_simp [ne_of_gt hw_pos]
    · rw [inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [ne_of_gt hw_pos]
    · rw [inner_smul_right, real_inner_self_eq_norm_sq]
      have : ((B_mis / ‖w‖) * ‖w‖ ^ 2) ^ 2 + σ ^ 2 * ‖w‖ ^ 2 = (B_mis ^ 2 + σ ^ 2) * ‖w‖ ^ 2 := by
        field_simp [ne_of_gt hw_pos]
      rw [this]
      exact mul_pos hpos (sq_pos_of_pos hw_pos)
  · -- Residual gate θ-invariance and in-span blind spot
    intro θ θ_tilde δ ε
    constructor
    · rw [add_assoc, map_add, hP_orth θ, zero_add]
    · rw [add_assoc, map_add, map_add, hP_orth θ, hP_orth θ_tilde, zero_add, zero_add]

end DeconfoundedSafeTransfer

#print axioms DeconfoundedSafeTransfer.shortcut_beats_phys_pred_loss
#print axioms DeconfoundedSafeTransfer.shortcut_beats_phys_gaussian_mi
#print axioms DeconfoundedSafeTransfer.shortcut_dominates_rank1_weighted_correlation
#print axioms DeconfoundedSafeTransfer.pure_shortcut_same_file_swap_zero_sensitivity
#print axioms DeconfoundedSafeTransfer.gauge_projection_strips_dc_and_scale
#print axioms DeconfoundedSafeTransfer.within_session_permutation_annihilates_nuisance_cov
#print axioms DeconfoundedSafeTransfer.within_session_nuisance_leakage_strictly_hurts_corr
#print axioms DeconfoundedSafeTransfer.action_diversity_annihilates_nuisance_leakage
#print axioms DeconfoundedSafeTransfer.action_operator_conjugacy_and_swap_gap
#print axioms DeconfoundedSafeTransfer.factorial_two_by_two_contrast_recovery
#print axioms DeconfoundedSafeTransfer.factorial_walsh_hadamard_parseval
#print axioms DeconfoundedSafeTransfer.pure_memorization_and_calibration_signatures
#print axioms DeconfoundedSafeTransfer.equivariant_operator_necessary_and_sufficient
#print axioms DeconfoundedSafeTransfer.misspecified_linear_risk_identity_and_wc_bound
#print axioms DeconfoundedSafeTransfer.naive_ls_ill_conditioned_blowup_witness
#print axioms DeconfoundedSafeTransfer.minimax_abs_cone_fallback_outside
#print axioms DeconfoundedSafeTransfer.minimax_abs_cone_strict_gain_inside
#print axioms DeconfoundedSafeTransfer.prior_adversarial_cone_kkt_and_residual_gate

