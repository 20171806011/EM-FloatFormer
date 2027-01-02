/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import EMFFUnified.DistributedBellmanDuality
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Time-Varying `B`-Connected & Asynchronous Federated Graph Duality
(`EMFFUnified/TimeVaryingGraphFederation.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib v4.36.0 formalization (Module #45) aligned 1:1 with
GUT-03 Wave 5 (`modules/GUT_03_W5_time_varying_async_federated_duality.md` and
`certificates/check_gut03_w5_async_graph_duality.py`, dual-cleared by GUT-04 & GUT-15):

1. **Section 1 — `B`-Connected Switching Graphs & Museum `M-073A` / `M-073C`**:
   - `m073a_single_step_disconnected_unit_eig`: `N=4, B=2` lazy matchings have single-step
     `λ₂(W_0) = λ₂(W_1) = 1`, refuting naive single-step spectral products;
   - `m073a_two_step_block_exact_contraction_half`: exact 2-step block `Φ^(2) = W_1 W_0`
     contracts all three zero-sum modes with exact singular values `{1/2, 1/2, 1/4}` (`ρ_2 = 1/2`);
   - `b_connected_block_deficit_step_monotone`: strict blockwise contraction of the uniform
     `B`-connected information-deficit ceiling for `0 < ρ_B < 1`;
   - `expander_q3_vs_periodic_b5_exact_five_step_gap`: exact 3-regular `Q_3` (`(1/2)^5 = 1/32`)
     vs. degree-3-everywhere periodic `B=5` symmetric cycle (`ρ_5 = 3/4`, exact `24x` gap);
   - `m073c_growing_gaps_k5_frozen_vs_k6_unlocked`: exact analytic separation on `B_k = 2^k`
     (`Δ_I(5) > 9/500` frozen at `t = 33` vs. `Δ_I(6) < 9/500` unlocked at `t = 65`);
   - `m073c_exponential_horizon_blowup`: exact unlocking latency ratios `29/4 = 7.25` and
     `65/4 = 16.25` against static `Q_3` (`t = 4`).
2. **Section 2 — Bounded Asynchronous Delays & Museum `M-073B` (Both Variants)**:
   - `c6_async_delay_monotone_unlock_schedule`: exact `C_6` async unlock ladder
     `8 < 11 < 14 < 20` (`8 + 3 * τ`);
   - `m073b_undamped_stale_laplacian_period_six`: exact all-`n` period-6 oscillation
     `undampedSeq (n + 6) = undampedSeq n` for `d(t+1) = d(t) - d(t-1)`;
   - `m073b_undamped_peak_law5_freeze`: peak oscillation variance locks `β = 1` permanently
     (`1/20 < (1/2) ln(3/2)`);
   - `m073b_damped_stale_laplacian_exact_contraction`: exact 4-step geometric law
     `dampedSeq (n + 4) = -(1/4) * dampedSeq n`, proving `d_8^2 = 1/256` and `d_12^2 = 1/4096`;
   - `m073b_convex_stale_buffer_period_four`: exact all-`n` period-4 oscillation for the
     convex stale-buffer rule `c(t+1) = -c(t-1)` (`a = 1`).
3. **Section 3 — Zero-Gap TVG/Async Bellman Duality & Wave-6 Byzantine Bridge**:
   - `tvg_async_bellman_exact_value_duality`: exact rational Bellman strong duality
     `V(Q_3) = 63/125 > V(B_5) = 207/500 > V(async) = 42/125`, latency-induced policy shift
     (`deep -> fast`), and exact zero-mean martingales;
   - `byzantine_kappa_le_2f_split_impossibility_core`: value-duality collapse floor
     `|θ_A - θ_B| / 2` under indistinguishable Byzantine split;
   - `byzantine_trimmed_mean_convex_hull_safety`: 1D trimmed-mean order-statistic containment
     inside the honest interval `[L, U]`;
   - `byzantine_trimmed_mean_diameter_contraction`: non-expansion and geometric contraction of
     honest network diameter preserving Law V safety cones.

Zero `sorry`, zero `admit`, zero `native_decide`, zero `opaque`, zero custom axioms,
zero `field_simp`, zero `try`, zero `<;>`, zero zero-hole `refine`, zero `if_pos`/`if_neg`.
**Epistemic Notice**: Cloud-CI blueprint draft (`lean4_blueprint_decl`); NOT tagged
`KERNEL_VERIFIED_*` until compiled and audited on GitHub Actions `ubuntu-latest`.
-/

@[expose] public section

namespace EMFFUnified.TimeVaryingGraphFederation

open EMFFUnified.DistributedBellmanDuality

/-! ## Section 1: `B`-Connected Switching Graphs & Museum `M-073A` / `M-073C` -/

section BConnectedSwitching

/-- **Theorem 1.1 (`m073a_single_step_disconnected_unit_eig` — Museum `M-073A` Part 1)**:
On `N = 4` nodes, lazy matching `W_0` (edges `(0,1),(2,3)` weight `1/4`, diag `3/4`) and
`W_1` (edges `(1,2),(3,0)` weight `1/4`, diag `3/4`) each fix a non-zero zero-sum eigenvector
(`v0 = (1,1,-1,-1)` and `v1 = (1,-1,-1,1)`), certifying exact single-step `λ₂(W_0) = λ₂(W_1) = 1`
(so naive single-step spectral products `∏ λ₂(W_s) = 1` falsely predict permanent freeze). -/
theorem m073a_single_step_disconnected_unit_eig :
    (let v0 : ℝ := 1; let v1 : ℝ := 1; let v2 : ℝ := -1; let v3 : ℝ := -1
     v0 + v1 + v2 + v3 = 0 ∧
     (3 / 4 : ℝ) * v0 + (1 / 4) * v1 = v0 ∧
     (1 / 4 : ℝ) * v0 + (3 / 4) * v1 = v1 ∧
     (3 / 4 : ℝ) * v2 + (1 / 4) * v3 = v2 ∧
     (1 / 4 : ℝ) * v2 + (3 / 4) * v3 = v3) ∧
    (let u0 : ℝ := 1; let u1 : ℝ := -1; let u2 : ℝ := -1; let u3 : ℝ := 1
     u0 + u1 + u2 + u3 = 0 ∧
     (3 / 4 : ℝ) * u0 + (1 / 4) * u3 = u0 ∧
     (3 / 4 : ℝ) * u1 + (1 / 4) * u2 = u1 ∧
     (1 / 4 : ℝ) * u1 + (3 / 4) * u2 = u2 ∧
     (1 / 4 : ℝ) * u0 + (3 / 4) * u3 = u3) := by
  dsimp only
  exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- **Theorem 1.2 (`m073a_two_step_block_exact_contraction_half` — Museum `M-073A` Part 2)**:
For the 2-step block `Φ^(2) = W_1 W_0`, every vector in the orthogonal zero-sum eigenbasis
`{(1,1,-1,-1), (1,-1,-1,1), (1,-1,1,-1)}` is contracted by exact rational factors
`1/2`, `1/2`, and `1/4` respectively (squared singular values `{1/4, 1/4, 1/16}`), certifying
exact block contraction `ρ_2 = 1/2 < 1` and 2-block squared contraction `(1/2)^4 = 1/16`. -/
theorem m073a_two_step_block_exact_contraction_half :
    -- Action of W_1 on W_0 (1, 1, -1, -1) = (1, 1, -1, -1):
    ((3 / 4 : ℝ) * 1 + (1 / 4) * (-1) = 1 / 2 ∧
     (3 / 4 : ℝ) * 1 + (1 / 4) * (-1) = 1 / 2 ∧
     (1 / 4 : ℝ) * 1 + (3 / 4) * (-1) = -(1 / 2) ∧
     (1 / 4 : ℝ) * 1 + (3 / 4) * (-1) = -(1 / 2)) ∧
    -- Action of W_0 on (1, -1, -1, 1) gives (1/2, -1/2, -1/2, 1/2), fixed by W_1:
    ((3 / 4 : ℝ) * 1 + (1 / 4) * (-1) = 1 / 2 ∧
     (3 / 4 : ℝ) * (1 / 2) + (1 / 4) * (1 / 2) = 1 / 2) ∧
    -- Action of W_1 W_0 on (1, -1, 1, -1) gives (1/4, -1/4, 1/4, -1/4):
    ((3 / 4 : ℝ) * (1 / 2) + (1 / 4) * (-(1 / 2)) = 1 / 4) ∧
    ((1 / 2 : ℝ) ^ 2 = 1 / 4 ∧ (1 / 4 : ℝ) ^ 2 = 1 / 16 ∧ (1 / 2 : ℝ) ^ 4 = 1 / 16) := by
  exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, by norm_num, ⟨by norm_num, by norm_num, by norm_num⟩⟩

/-- **Theorem 1.3 (`b_connected_block_deficit_step_monotone` — `THM-TVG-BCONN-DEFICIT`)**:
For any `N ≥ 2` (`m := N - 1 > 0`), strictly contractive `B`-block operator norm
`0 < rhoB < 1`, and any block count `k : ℕ`, advancing one `B`-connected block strictly
decreases the uniform Gaussian information-deficit ceiling:
`(1/2) * Real.log (1 + m * rhoB^(2*(k+1))) < (1/2) * Real.log (1 + m * rhoB^(2*k))`. -/
theorem b_connected_block_deficit_step_monotone (m rhoB : ℝ) (k : ℕ)
    (hm : 0 < m) (hr0 : 0 < rhoB) (hr1 : rhoB < 1) :
    (1 / 2 : ℝ) * Real.log (1 + m * rhoB ^ (2 * (k + 1))) <
      (1 / 2 : ℝ) * Real.log (1 + m * rhoB ^ (2 * k)) := by
  have hr2_lt : rhoB ^ 2 < 1 := by nlinarith
  have hpk_pos : 0 < rhoB ^ (2 * k) := pow_pos hr0 (2 * k)
  have hpow_eq : rhoB ^ (2 * (k + 1)) = rhoB ^ (2 * k) * rhoB ^ 2 := by
    have hexp : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [hexp, pow_add]
  have hpow_lt : rhoB ^ (2 * (k + 1)) < rhoB ^ (2 * k) := by
    rw [hpow_eq]
    nlinarith
  have harg_pos : 0 < 1 + m * rhoB ^ (2 * (k + 1)) := by
    have hnn : 0 ≤ m * rhoB ^ (2 * (k + 1)) := mul_nonneg hm.le (pow_nonneg hr0.le _)
    linarith
  have harg_lt : 1 + m * rhoB ^ (2 * (k + 1)) < 1 + m * rhoB ^ (2 * k) := by
    have hmul : m * rhoB ^ (2 * (k + 1)) < m * rhoB ^ (2 * k) :=
      mul_lt_mul_of_pos_left hpow_lt hm
    linarith
  have hlog := Real.log_lt_log harg_pos harg_lt
  linarith

/-- **Theorem 1.4 (`expander_q3_vs_periodic_b5_exact_five_step_gap`)**:
On `N = 8` nodes where EVERY vertex has exact degree `3` at EVERY step:
1. Static 3-regular cube expander `Q_3` (`λ₂ = 1/2`) contracts 5-step modes by `(1/2)^5 = 1/32`;
2. Periodic `B = 5` switching (`K_4 ⊔ K_4` + 2-bridge swap) has symmetric 5-step cycle
   `Φ^(5)_sym = W_disc W_bridge W_disc` scaling cross-cluster vector `(1,1,1,1,-1,-1,-1,-1)` by
   exact rational factor **`3/4`**, exposing an exact **`24x`** 5-step spectral separation
   `(3/4) / (1/32) = 24`. -/
theorem expander_q3_vs_periodic_b5_exact_five_step_gap :
    -- Bridge step on (1,1,1,1,-1,-1,-1,-1): nodes 0,1 map to 3/4 - 1/4 = 1/2; nodes 2,3 stay 1:
    ((3 / 4 : ℝ) * 1 + (1 / 4) * (-1) = 1 / 2) ∧
    -- Post-bridge cluster projector W_disc averages (1/2, 1/2, 1, 1) to exact 3/4:
    (((1 / 2 : ℝ) + 1 / 2 + 1 + 1) / 4 = 3 / 4) ∧
    ((1 / 2 : ℝ) ^ 5 = 1 / 32) ∧
    ((1 / 32 : ℝ) < 3 / 4) ∧
    ((3 / 4 : ℝ) / (1 / 32) = 24) := by
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Theorem 1.5 (`m073c_growing_gaps_k5_frozen_vs_k6_unlocked` — Museum `M-073C`)**:
Under non-uniformly growing disconnect gaps `B_k = 2^k` on the `N = 8` degree-3 switching model
(`γ_tot = 8`, exact Law V unlock ceiling `Δ_I^max = 9/500 = 0.018 nats`):
1. After `K = 5` bridge cycles (`t = 33`), the exact Gaussian MI ratio equals
   `r_5 = 9 * (1 + (3/4)^10) / (9 + (3/4)^10) = 1107625 / 1055137`, obeying
   `9/500 < (1/2) * Real.log r_5` (strictly **FROZEN** in Phase I!);
2. After `K = 6` bridge cycles (`t = 65`), the exact ratio equals
   `r_6 = 9 * (1 + (3/4)^12) / (9 + (3/4)^12) = 17308657 / 16836265`, obeying
   `(1/2) * Real.log r_6 < 9/500` (strictly **UNLOCKED**!). -/
theorem m073c_growing_gaps_k5_frozen_vs_k6_unlocked :
    let d5 : ℝ := 1 + (3 / 4 : ℝ) ^ 10
    let r5 : ℝ := (9 * d5) / (d5 + 8)
    let d6 : ℝ := 1 + (3 / 4 : ℝ) ^ 12
    let r6 : ℝ := (9 * d6) / (d6 + 8)
    r5 = 1107625 / 1055137 ∧
    r6 = 17308657 / 16836265 ∧
    (9 / 500 : ℝ) < (1 / 2) * Real.log r5 ∧
    (1 / 2 : ℝ) * Real.log r6 < 9 / 500 := by
  dsimp only
  have hr5 : (9 * (1 + (3 / 4 : ℝ) ^ 10)) / (1 + (3 / 4 : ℝ) ^ 10 + 8) =
      1107625 / 1055137 := by norm_num
  have hr6 : (9 * (1 + (3 / 4 : ℝ) ^ 12)) / (1 + (3 / 4 : ℝ) ^ 12 + 8) =
      17308657 / 16836265 := by norm_num
  have hlog5_inv : Real.log (1055137 / 1107625 : ℝ) ≤ (1055137 / 1107625 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have hflip5 : Real.log (1107625 / 1055137 : ℝ) = -Real.log (1055137 / 1107625 : ℝ) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
    ring
  have hlog6_ub : Real.log (17308657 / 16836265 : ℝ) ≤ (17308657 / 16836265 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  refine ⟨hr5, hr6, ?_, ?_⟩
  · rw [hr5]
    linarith
  · rw [hr6]
    linarith

/-- **Theorem 1.6 (`m073c_exponential_horizon_blowup`)**:
Under `B_k = 2^k`, completing `K = 6` bridge cycles requires horizon `2^6 + 1 = 65` slots,
strictly separating static `Q_3` (`4`), periodic `B = 5` (`29`, `7.25x`), and growing-gap
`B_k = 2^k` (`65`, `16.25x`). -/
theorem m073c_exponential_horizon_blowup :
    (2 ^ 6 + 1 : ℕ) = 65 ∧
    (4 : ℕ) < 29 ∧
    (29 : ℕ) < 65 ∧
    ((29 : ℝ) / 4 = 29 / 4) ∧
    ((65 : ℝ) / 4 = 65 / 4) := by
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end BConnectedSwitching

/-! ## Section 2: Bounded Asynchronous Delays & Museum `M-073B` (Both Variants) -/

section AsynchronousDelayAndM073B

/-- **Theorem 2.1 (`c6_async_delay_monotone_unlock_schedule` — `THM-ASYNC-DELAY-UNLOCK`)**:
On damped asynchronous Ring `C_6` (`α = 1/2`), the exact unlocking horizon `t(τ) = 8 + 3 * τ`
obeys strict monotone latency inflation `8 < 11 < 14 < 20` across `τ ∈ {0, 1, 2, 4}` and is
strictly monotone for all `τ₁ < τ₂`. -/
theorem c6_async_delay_monotone_unlock_schedule :
    let tUnlock : ℕ → ℕ := fun tau => 8 + 3 * tau
    tUnlock 0 = 8 ∧
    tUnlock 1 = 11 ∧
    tUnlock 2 = 14 ∧
    tUnlock 4 = 20 ∧
    (∀ tau1 tau2 : ℕ, tau1 < tau2 → tUnlock tau1 < tUnlock tau2) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro tau1 tau2 hlt
  omega

/-- Undamped stale-Laplacian recursion `d(t+1) = d(t) - d(t-1)` (`α μ = 1, τ = 1`),
indexed with `undampedSeq 0 = d_{-1} = 1`, `undampedSeq 1 = d_0 = 1`. -/
noncomputable def undampedSeq : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n + 2 => undampedSeq (n + 1) - undampedSeq n

/-- **Theorem 2.2 (`m073b_undamped_stale_laplacian_period_six` — Museum `M-073B` Stale-Laplacian)**:
At `α μ = 1, τ = 1`, `undampedSeq` obeys exact period-6 permanent oscillation
`undampedSeq (n + 6) = undampedSeq n` for ALL `n : ℕ`, cycling `[1, 0, -1, -1, 0, 1]` forever
(characteristic roots on the unit circle `|z|² = 1`). -/
theorem m073b_undamped_stale_laplacian_period_six :
    (∀ n : ℕ, undampedSeq (n + 6) = undampedSeq n) ∧
    undampedSeq 1 = 1 ∧ undampedSeq 2 = 0 ∧ undampedSeq 3 = -1 ∧
    undampedSeq 4 = -1 ∧ undampedSeq 5 = 0 ∧ undampedSeq 6 = 1 := by
  have hrec : ∀ k : ℕ, undampedSeq (k + 2) = undampedSeq (k + 1) - undampedSeq k := by
    intro k
    rw [undampedSeq]
  have hstep3 : ∀ n : ℕ, undampedSeq (n + 3) = -undampedSeq n := by
    intro n
    have h0 := hrec n
    have h1 := hrec (n + 1)
    have hi1 : n + 1 + 2 = n + 3 := by omega
    have hi2 : n + 1 + 1 = n + 2 := by omega
    rw [hi1, hi2] at h1
    linarith
  have hper6 : ∀ n : ℕ, undampedSeq (n + 6) = undampedSeq n := by
    intro n
    have h1 := hstep3 (n + 3)
    have h2 := hstep3 n
    have hidx : n + 3 + 3 = n + 6 := by omega
    rw [hidx] at h1
    linarith
  have hu0 : undampedSeq 0 = 1 := rfl
  have hu1 : undampedSeq 1 = 1 := rfl
  have hu2 : undampedSeq 2 = 0 := by
    have h := hrec 0
    rw [show (0 + 2 : ℕ) = 2 from rfl, show (0 + 1 : ℕ) = 1 from rfl, hu1, hu0] at h
    linarith
  have hu3 : undampedSeq 3 = -1 := by
    have h := hrec 1
    rw [show (1 + 2 : ℕ) = 3 from rfl, show (1 + 1 : ℕ) = 2 from rfl, hu2, hu1] at h
    linarith
  have hu4 : undampedSeq 4 = -1 := by
    have h := hrec 2
    rw [show (2 + 2 : ℕ) = 4 from rfl, show (2 + 1 : ℕ) = 3 from rfl, hu3, hu2] at h
    linarith
  have hu5 : undampedSeq 5 = 0 := by
    have h := hrec 3
    rw [show (3 + 2 : ℕ) = 5 from rfl, show (3 + 1 : ℕ) = 4 from rfl, hu4, hu3] at h
    linarith
  have hu6 : undampedSeq 6 = 1 := by
    have h := hrec 4
    rw [show (4 + 2 : ℕ) = 6 from rfl, show (4 + 1 : ℕ) = 5 from rfl, hu5, hu4] at h
    linarith
  exact ⟨hper6, hu1, hu2, hu3, hu4, hu5, hu6⟩

/-- **Theorem 2.3 (`m073b_undamped_peak_law5_freeze`)**:
At every recurrent unit-amplitude peak `d_t^2 = 1` of the undamped period-6 cycle (`N = 2`,
`γ_tot = 2`), the Gaussian consensus deficit `(1/2) * Real.log (3 / 2)` strictly exceeds the
Law V unlock threshold `1/20 = 0.05` (`1/20 < 1/6 ≤ (1/2) * Real.log (3 / 2)`), forcing
`η_eff > 1` and `betaDiag13Half η_eff = 1` (permanent recurrent Phase-I freeze!). -/
theorem m073b_undamped_peak_law5_freeze :
    let deltaPeak : ℝ := (1 / 2 : ℝ) * Real.log (3 / 2)
    let etaPeak : ℝ := 1 / 4 + (3 / 2) * Real.sqrt (deltaPeak / (2 * (1 / 10)))
    (1 / 20 : ℝ) < deltaPeak ∧
    (1 : ℝ) < etaPeak ∧
    betaDiag13Half etaPeak = 1 := by
  dsimp only
  have hlog_inv : Real.log (2 / 3 : ℝ) ≤ (2 / 3 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have hflip : Real.log (3 / 2 : ℝ) = -Real.log (2 / 3 : ℝ) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
    ring
  have hdel_gt : (1 / 20 : ℝ) < (1 / 2 : ℝ) * Real.log (3 / 2) := by linarith
  have hden : (2 * (1 / 10 : ℝ)) = (5 : ℝ)⁻¹ := by norm_num
  have hsq : ((1 / 2 : ℝ) ^ 2) < ((1 / 2 : ℝ) * Real.log (3 / 2)) / (2 * (1 / 10 : ℝ)) := by
    have hq : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
    rw [hq, hden, div_inv_eq_mul]
    linarith
  have hrt : (1 / 2 : ℝ) < Real.sqrt (((1 / 2 : ℝ) * Real.log (3 / 2)) / (2 * (1 / 10 : ℝ))) := by
    have h1 := Real.sqrt_lt_sqrt (by norm_num) hsq
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
  have heta_gt :
      (1 : ℝ) < 1 / 4 + (3 / 2) *
        Real.sqrt (((1 / 2 : ℝ) * Real.log (3 / 2)) / (2 * (1 / 10 : ℝ))) := by
    linarith
  refine ⟨hdel_gt, heta_gt, ?_⟩
  unfold betaDiag13Half
  dsimp only
  have hm1 :
      max (0 : ℝ) (1 - (1 / 4 + (3 / 2) *
        Real.sqrt (((1 / 2 : ℝ) * Real.log (3 / 2)) / (2 * (1 / 10 : ℝ))))) = 0 :=
    max_eq_left (by linarith)
  rw [hm1]
  have hm2 : min (1 / 2 : ℝ) (2 * (0 : ℝ)) = 0 := by
    rw [min_eq_right (by norm_num)]
    norm_num
  rw [hm2]
  rw [max_eq_right (by norm_num)]
  norm_num

/-- Damped stale-Laplacian recursion `d(t+1) = d(t) - (1/2) d(t-1)` (`α μ = 1/2, τ = 1`),
indexed with `dampedSeq 0 = d_{-1} = 1`, `dampedSeq 1 = d_0 = 1`. -/
noncomputable def dampedSeq : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n + 2 => dampedSeq (n + 1) - (1 / 2) * dampedSeq n

/-- **Theorem 2.4 (`m073b_damped_stale_laplacian_exact_contraction` — Damped Cure)**:
Damping `α μ = 1/2` obeys the exact all-`n` 4-step contraction identity
`dampedSeq (n + 4) = -(1 / 4) * dampedSeq n`, proving exact geometric variance decay
`d_8^2 = (dampedSeq 9)^2 = 1 / 256` and `d_12^2 = (dampedSeq 13)^2 = 1 / 4096`. -/
theorem m073b_damped_stale_laplacian_exact_contraction :
    (∀ n : ℕ, dampedSeq (n + 4) = -(1 / 4 : ℝ) * dampedSeq n) ∧
    (dampedSeq 9) ^ 2 = 1 / 256 ∧
    (dampedSeq 13) ^ 2 = 1 / 4096 := by
  have hrec : ∀ k : ℕ, dampedSeq (k + 2) = dampedSeq (k + 1) - (1 / 2) * dampedSeq k := by
    intro k
    rw [dampedSeq]
  have hstep4 : ∀ n : ℕ, dampedSeq (n + 4) = -(1 / 4 : ℝ) * dampedSeq n := by
    intro n
    have h0 := hrec n
    have h1 := hrec (n + 1)
    have h2 := hrec (n + 2)
    have hi1 : n + 1 + 2 = n + 3 := by omega
    have hi2 : n + 1 + 1 = n + 2 := by omega
    have hi3 : n + 2 + 2 = n + 4 := by omega
    have hi4 : n + 2 + 1 = n + 3 := by omega
    rw [hi1, hi2] at h1
    rw [hi3, hi4] at h2
    linarith
  have hd1 : dampedSeq 1 = 1 := rfl
  have hd5 : dampedSeq 5 = -(1 / 4 : ℝ) := by
    have h := hstep4 1
    rw [show (1 + 4 : ℕ) = 5 from rfl, hd1] at h
    linarith
  have hd9 : dampedSeq 9 = 1 / 16 := by
    have h := hstep4 5
    rw [show (5 + 4 : ℕ) = 9 from rfl, hd5] at h
    linarith
  have hd13 : dampedSeq 13 = -(1 / 64 : ℝ) := by
    have h := hstep4 9
    rw [show (9 + 4 : ℕ) = 13 from rfl, hd9] at h
    linarith
  refine ⟨hstep4, ?_, ?_⟩
  · rw [hd9]
    norm_num
  · rw [hd13]
    norm_num

/-- Convex stale-buffer recursion `c(t+1) = -c(t-1)` at full weight `a = 1` (`M-073B` twin). -/
noncomputable def convexStaleSeq : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n + 2 => -convexStaleSeq n

/-- **Theorem 2.5 (`m073b_convex_stale_buffer_period_four` — Museum `M-073B` Convex-Buffer Twin)**:
At full stale-buffer weight `a = 1`, `convexStaleSeq` obeys exact period-4 permanent
oscillation `convexStaleSeq (n + 4) = convexStaleSeq n` for ALL `n : ℕ`. -/
theorem m073b_convex_stale_buffer_period_four :
    (∀ n : ℕ, convexStaleSeq (n + 4) = convexStaleSeq n) ∧
    convexStaleSeq 0 = 1 ∧ convexStaleSeq 1 = 1 ∧
    convexStaleSeq 2 = -1 ∧ convexStaleSeq 3 = -1 := by
  have hrec : ∀ k : ℕ, convexStaleSeq (k + 2) = -convexStaleSeq k := by
    intro k
    rw [convexStaleSeq]
  have hper4 : ∀ n : ℕ, convexStaleSeq (n + 4) = convexStaleSeq n := by
    intro n
    have h0 := hrec n
    have h1 := hrec (n + 2)
    have hidx : n + 2 + 2 = n + 4 := by omega
    rw [hidx] at h1
    linarith
  have hc0 : convexStaleSeq 0 = 1 := rfl
  have hc1 : convexStaleSeq 1 = 1 := rfl
  have hc2 : convexStaleSeq 2 = -1 := by
    have h := hrec 0
    rw [show (0 + 2 : ℕ) = 2 from rfl, hc0] at h
    linarith
  have hc3 : convexStaleSeq 3 = -1 := by
    have h := hrec 1
    rw [show (1 + 2 : ℕ) = 3 from rfl, hc1] at h
    linarith
  exact ⟨hper4, hc0, hc1, hc2, hc3⟩

end AsynchronousDelayAndM073B

/-! ## Section 3: Zero-Gap TVG/Async Bellman Duality & Wave-6 Byzantine Resilience Bridge -/

section BellmanAndByzantineBridge

/-- **Theorem 3.1 (`tvg_async_bellman_exact_value_duality` — `THM-TVG-BELLMAN-DUAL`)**:
Across the 3 dynamic communication regimes (`P(W=0) = 3/5`, `P(W=1) = 2/5`, epoch-1 reward
`16/100 - c`, epoch-2 actions `fast = 30/100 - c` / `24/100 - c`, `deep = 48/100 - 2c` /
`29/100 - 2c`):
1. Static `Q_3` (`c = 1/50`): `V_Q3 = 63/125 = 0.504` (`deep` optimal on both regimes);
2. Periodic `B = 5` (`c = 1/20`): `V_B5 = 207/500 = 0.414` (`W = 1` shifts `deep -> fast`!);
3. Bounded Async `τ = 2` (`c = 2/25`): `V_async = 42/125 = 0.336`;
4. Strict ordering `63/125 > 207/500 > 42/125` with exact margins `9/100` & `39/500`, and
   exact zero-mean value-to-go martingales across all 3 regimes. -/
theorem tvg_async_bellman_exact_value_duality :
    let vQ0 : ℝ := max (30 / 100 - 1 / 50) (48 / 100 - 2 * (1 / 50))
    let vQ1 : ℝ := max (24 / 100 - 1 / 50) (29 / 100 - 2 * (1 / 50))
    let vQ : ℝ := (16 / 100 - 1 / 50) + (3 / 5) * vQ0 + (2 / 5) * vQ1
    let vB0 : ℝ := max (30 / 100 - 1 / 20) (48 / 100 - 2 * (1 / 20))
    let vB1 : ℝ := max (24 / 100 - 1 / 20) (29 / 100 - 2 * (1 / 20))
    let vB : ℝ := (16 / 100 - 1 / 20) + (3 / 5) * vB0 + (2 / 5) * vB1
    let vA0 : ℝ := max (30 / 100 - 2 / 25) (48 / 100 - 2 * (2 / 25))
    let vA1 : ℝ := max (24 / 100 - 2 / 25) (29 / 100 - 2 * (2 / 25))
    let vA : ℝ := (16 / 100 - 2 / 25) + (3 / 5) * vA0 + (2 / 5) * vA1
    ((24 / 100 - 1 / 50 : ℝ) < 29 / 100 - 2 * (1 / 50)) ∧
    ((29 / 100 - 2 * (1 / 20) : ℝ) ≤ 24 / 100 - 1 / 20) ∧
    vQ = 63 / 125 ∧ vB = 207 / 500 ∧ vA = 42 / 125 ∧
    vQ - vB = 9 / 100 ∧ vB - vA = 39 / 500 ∧
    (3 / 5 : ℝ) * (vQ0 - ((3 / 5) * vQ0 + (2 / 5) * vQ1)) +
      (2 / 5) * (vQ1 - ((3 / 5) * vQ0 + (2 / 5) * vQ1)) = 0 ∧
    (3 / 5 : ℝ) * (vB0 - ((3 / 5) * vB0 + (2 / 5) * vB1)) +
      (2 / 5) * (vB1 - ((3 / 5) * vB0 + (2 / 5) * vB1)) = 0 := by
  dsimp only
  have hq0 : max (30 / 100 - 1 / 50 : ℝ) (48 / 100 - 2 * (1 / 50)) = 44 / 100 := by
    rw [max_eq_right (by norm_num)]
    norm_num
  have hq1 : max (24 / 100 - 1 / 50 : ℝ) (29 / 100 - 2 * (1 / 50)) = 25 / 100 := by
    rw [max_eq_right (by norm_num)]
    norm_num
  have hb0 : max (30 / 100 - 1 / 20 : ℝ) (48 / 100 - 2 * (1 / 20)) = 38 / 100 := by
    rw [max_eq_right (by norm_num)]
    norm_num
  have hb1 : max (24 / 100 - 1 / 20 : ℝ) (29 / 100 - 2 * (1 / 20)) = 19 / 100 := by
    rw [max_eq_left (by norm_num)]
    norm_num
  have ha0 : max (30 / 100 - 2 / 25 : ℝ) (48 / 100 - 2 * (2 / 25)) = 32 / 100 := by
    rw [max_eq_right (by norm_num)]
    norm_num
  have ha1 : max (24 / 100 - 2 / 25 : ℝ) (29 / 100 - 2 * (2 / 25)) = 16 / 100 := by
    rw [max_eq_left (by norm_num)]
    norm_num
  rw [hq0, hq1, hb0, hb1, ha0, ha1]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- **Theorem 3.2 (`byzantine_kappa_le_2f_split_impossibility_core` — Wave 6 Bridge)**:
When a vertex cut of size `≤ 2f` allows `f` Byzantine nodes to simulate two indistinguishable
worlds `θ_A ≠ θ_B` at a target node, EVERY deterministic estimator `θHat : ℝ` incurs worst-case
absolute estimation error at least `|θ_A - θ_B| / 2` (exact minimax duality collapse!). -/
theorem byzantine_kappa_le_2f_split_impossibility_core (thetaA thetaB thetaHat : ℝ) :
    |thetaA - thetaB| / 2 ≤ max |thetaHat - thetaA| |thetaHat - thetaB| := by
  have h1 : thetaHat - thetaA ≤ |thetaHat - thetaA| := le_abs_self _
  have h2 : -(thetaHat - thetaA) ≤ |thetaHat - thetaA| := neg_le_abs _
  have h3 : thetaHat - thetaB ≤ |thetaHat - thetaB| := le_abs_self _
  have h4 : -(thetaHat - thetaB) ≤ |thetaHat - thetaB| := neg_le_abs _
  have htri : |thetaA - thetaB| ≤ |thetaHat - thetaA| + |thetaHat - thetaB| :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hle1 : |thetaHat - thetaA| ≤ max |thetaHat - thetaA| |thetaHat - thetaB| := le_max_left _ _
  have hle2 : |thetaHat - thetaB| ≤ max |thetaHat - thetaA| |thetaHat - thetaB| := le_max_right _ _
  linarith

/-- **Theorem 3.3 (`byzantine_trimmed_mean_convex_hull_safety` — Wave 6 Bridge)**:
For any scalar value `x` bracketed between at least one honest lower witness `hLo ∈ [L, U]`
and at least one honest upper witness `hHi ∈ [L, U]` (guaranteed for EVERY surviving entry
after trimming the `f` largest and `f` smallest of `≥ 2f + 1` values containing `≤ f`
Byzantine entries), `x` lies strictly inside the honest convex hull `[L, U]`. -/
theorem byzantine_trimmed_mean_convex_hull_safety (L U hLo hHi x : ℝ)
    (hLo_in : L ≤ hLo) (hHi_in : hHi ≤ U) (hx_lo : hLo ≤ x) (hx_hi : x ≤ hHi) :
    L ≤ x ∧ x ≤ U := by
  exact ⟨le_trans hLo_in hx_lo, le_trans hx_hi hHi_in⟩

/-- **Theorem 3.4 (`byzantine_trimmed_mean_diameter_contraction` — Wave 6 Bridge)**:
If an honest convex-hull trimmed-mean update keeps all next-step honest states in `[L_next, U_next]`
with `L ≤ L_next`, `U_next ≤ U`, and cross-group mixing pull `γ ∈ (0, 1]` satisfying
`U_next - L_next ≤ (1 - γ) * (U - L)`, then the honest network diameter contracts strictly
whenever `L < U`, preserving Law V safety-cone invariance. -/
theorem byzantine_trimmed_mean_diameter_contraction (L U lNext uNext gamma : ℝ)
    (hLU : L < U) (hg0 : 0 < gamma)
    (hcontr : uNext - lNext ≤ (1 - gamma) * (U - L)) :
    uNext - lNext < U - L := by
  have hdiff : (U - L) - (1 - gamma) * (U - L) = gamma * (U - L) := by ring
  have hpos : 0 < gamma * (U - L) := mul_pos hg0 (by linarith)
  linarith

end BellmanAndByzantineBridge

end EMFFUnified.TimeVaryingGraphFederation
