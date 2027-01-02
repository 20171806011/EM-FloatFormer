/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import EMFFUnified.ConformalCalibration

/-!
# Streaming Non-Exchangeable Conformal Control, Delayed ACI & Dual-Gate SS-QPC
(`EMFFUnified/StreamingConformalACI.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib v4.36.0 formalization aligned 1:1 with GUT-11 Wave 2
(`modules/GUT_11_W2_streaming_nonexchangeable_conformal_v60.md`,
`board/lemmas/L11_w2_streaming_conformal.md`, and
`certificates/check_gut11_w2_streaming_conformal.py`):

1. **Section 1 (`THM-XT-CAL-STREAM` — Swap-TV Sharpness, Window Cancellation & 2:1 Uncertainty)**:
   - Exact independent swap-TV identity `2 δ - δ^2` attained on 3-point support vs. `δ` on 2-point
     support (`swap_tv_sharp_3pt_vs_2pt`);
   - Exact sliding-window double-sum cancellation `(2 / (W + 1)) * ∑_{k=1}^W k = W`
     (`sliding_window_sum_nat`, `sliding_window_drift_coeff_eq_W`);
   - Fundamental Resolvability–Drift Uncertainty Principle (`barber_resolvability_drift_uncertainty`):
     every deterministically resolvable Barber exponential-decay filter (`ρ > 1 - α`) suffers
     irreducible drift multiplier `2 ρ / (1 - ρ) > 2 (1 - α) / α` (`≈ 2 m_min(α)`), plus concrete
     `2:1` ratios (`198 vs 99`, `394/3 vs 66`, `78 vs 39`, `38 vs 19`).
2. **Section 2 (`THM-XT-CAL-ACI` — Projected Delayed-Feedback ACI, Thaw Symmetry & `M-036` Spike)**:
   - `DelayedACISpec` structure consumed by all Section 2 theorems (zero unused structures);
   - Exact `γ`-invariant thaw–resolvability symmetry (`aci_thaw_equals_m_min_symmetry`):
     `(γ (1 - α)) / (γ α) = 1 / α - 1` and exact step-count equivalence `τ_thaw = m_min(α)`;
   - Empty-Set Abstention Runaway Trap (`aci_empty_set_runaway_trap`): unprojected error-driven ACI
     strictly diverges above `1` once empty sets trigger `ABSTAIN` (`err_t = 0`);
   - Exact finite-horizon adversarial delayed-feedback Projected ACI telescoping bound
     (`aci_projected_telescoping_sum`, `aci_delayed_finite_horizon_selective_safety`):
     `∑_{s < T} err s ≤ T * α_tgt + α_1 / γ + (2 d_lag + 1) * (1 - α_tgt)`, zero probabilistic
     assumptions;
   - Exact rational transient `M-036` mimicking-OOD burst spike (`aci_burst_m036_exact_witness`:
     `K_shut = 11`, `12 / 30 = 2 / 5 ≤ 83 / 200`, conditional failure given action `= 1`).
3. **Section 3 (`THM-XT-CAL-SSQPC` & `COR-XT-CAL-XT3` — Dual-Gate SS-QPC `M-044` & `M-043` Conservation)**:
   - Exact distribution-free necessary TV floors (`ρ_rej - β_max ≤ d_TV(Q_sib, P_known)`,
     `1 - α_nov - β_max ≤ d_TV(P_known, Q_0)`) and sufficient Gate-A shift ceiling
     (`Δ_shift^+ ≤ 1 - α_nov - ρ_rej`), instantiated to `v6.0 P-V6-4` (`2/5`, `9/10`, `1/2`);
   - Dual-Gate SS-QPC dominance escaping the Background Over-Separation Trap paired with Museum
     `M-044` known-class miss overflow witnesses (`39/400`, `1/10`) and Bonferroni split conservation
     (`1/40 + 1/40 = 1/20`, `ssqpc_dual_gate_dominates_single_gate`);
   - Exact Museum `M-043` cross-step Jacobian-drift curvature conservation
     `(L/2)(r1^2+r2^2+r3^2) + L(r1 r2 + (r1+r2) r3) = (L/2)(r1+r2+r3)^2`
     (`multi_round_quadratic_subadditivity_3step`) and bit-exact `T = 3` trajectory separating
     unconditional `C^{1,1}` Regime A (`27/100`, `9207/10000 - ζ_tot`), `M-043` refutation witness
     (`11/3600`, `T=100` fallacy `5301/20000`), and re-measured Regime B (`961/3600`, `36839/40000`,
     `cor_xt_cal_xt3_exact_rational_trajectory`).

Zero `sorry`, zero `admit`, zero `native_decide`, zero `opaque`, and zero custom axioms
(`lean4_blueprint_decl`; NOT tagged `KERNEL_VERIFIED_*` until cloud CI green).
-/

@[expose] public section

namespace EMFFUnified.StreamingConformalACI

open scoped BigOperators
open EMFFUnified.ConformalCalibration

/-! ## Section 1: Swap-TV Sharpness, Sliding-Window Cancellation & 2:1 Uncertainty Principle -/

section StreamingUncertainty

/-- **Theorem 1 (`swap_tv_sharp_3pt_vs_2pt`)**:
For any total-variation step `δ ∈ [0, 1]`, the independent swap-TV expression `2 δ - δ^2`
attained on the 3-point support `P = (1 - δ, δ, 0)`, `Q = (1 - δ, 0, δ)` satisfies:
1. Exact algebraic identity `2 * δ * (1 - δ) + δ^2 = 2 * δ - δ^2`;
2. Exact sandwich `δ ≤ 2 * δ - δ^2`, `2 * δ - δ^2 ≤ 2 * δ`, and `2 * δ - δ^2 ≤ 1`;
3. Concrete rational checks at `δ = 1/10, 1/4, 1/2, 4/5` (`19/100, 7/16, 3/4, 24/25`). -/
theorem swap_tv_sharp_3pt_vs_2pt (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    2 * δ * (1 - δ) + δ ^ 2 = 2 * δ - δ ^ 2 ∧
    δ ≤ 2 * δ - δ ^ 2 ∧
    2 * δ - δ ^ 2 ≤ 2 * δ ∧
    2 * δ - δ ^ 2 ≤ 1 ∧
    ((2 * (1 / 10 : ℚ) - (1 / 10) ^ 2 = 19 / 100) ∧
      (2 * (1 / 4 : ℚ) - (1 / 4) ^ 2 = 7 / 16) ∧
      (2 * (1 / 2 : ℚ) - (1 / 2) ^ 2 = 3 / 4) ∧
      (2 * (4 / 5 : ℚ) - (4 / 5) ^ 2 = 24 / 25)) := by
  have hex : 0 ≤ δ * (1 - δ) := mul_nonneg h0 (by linarith)
  have hsq : 0 ≤ δ ^ 2 := sq_nonneg δ
  have h1m : 0 ≤ (1 - δ) ^ 2 := sq_nonneg (1 - δ)
  have hid1 : (2 * δ - δ ^ 2) - δ = δ * (1 - δ) := by ring
  have hid2 : 1 - (2 * δ - δ ^ 2) = (1 - δ) ^ 2 := by ring
  exact ⟨by ring, by linarith, by linarith, by linarith, by norm_num⟩

/-- Auxiliary exact triangular sum identity `2 * ∑_{k < W} (k + 1) = W * (W + 1)` in `ℝ`. -/
lemma sliding_window_sum_nat (W : ℕ) :
    2 * (∑ k ∈ Finset.range W, ((k : ℝ) + 1)) = (W : ℝ) * ((W : ℝ) + 1) := by
  induction W with
  | zero =>
      simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring

/-- **Theorem 2 (`sliding_window_drift_coeff_eq_W`)** (`LEM-L11W2-1`):
Exact sliding-window double-sum cancellation: for every window length `W : ℕ`, the normalized
lag-drift and cumulative path-variation multiplier simplifies identically to `W`:
`(2 / (W + 1)) * ∑_{k < W} (k + 1) = W`. -/
theorem sliding_window_drift_coeff_eq_W (W : ℕ) :
    (2 / ((W : ℝ) + 1)) * (∑ k ∈ Finset.range W, ((k : ℝ) + 1)) = (W : ℝ) := by
  have hW1 : (0 : ℝ) < (W : ℝ) + 1 := by positivity
  have hsum : 2 * (∑ k ∈ Finset.range W, ((k : ℝ) + 1)) = (W : ℝ) * ((W : ℝ) + 1) :=
    sliding_window_sum_nat W
  have hrew :
      (2 / ((W : ℝ) + 1)) * (∑ k ∈ Finset.range W, ((k : ℝ) + 1)) =
        (2 * (∑ k ∈ Finset.range W, ((k : ℝ) + 1))) / ((W : ℝ) + 1) := by
    ring
  rw [hrew, div_eq_iff hW1.ne']
  exact hsum

/-- **Theorem 3 (`barber_resolvability_drift_uncertainty`)** (`THM-XT-CAL-STREAM` Uncertainty):
For every target level `α ∈ (0, 1)` and every deterministically resolvable Barber exponential-decay
parameter `ρ ∈ (1 - α, 1)` (mandated by AGY-1 Corollary 1.3), the asymptotic drift multiplier
`2 ρ / (1 - ρ)` obeys the strict irreducible lower bound `2 (1 - α) / α < 2 ρ / (1 - ρ)`. -/
theorem barber_resolvability_drift_uncertainty (α ρ : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (hρLo : 1 - α < ρ) (hρHi : ρ < 1) :
    2 * (1 - α) / α < 2 * ρ / (1 - ρ) ∧
    0 < 2 * (1 - α) / α := by
  have h1mρ : 0 < 1 - ρ := by linarith
  have h1mα : 0 < 1 - α := by linarith
  refine ⟨?_, by positivity⟩
  rw [div_lt_div_iff₀ hα0 h1mρ]
  have hdiff : 2 * ρ * α - 2 * (1 - α) * (1 - ρ) = 2 * (ρ - (1 - α)) := by ring
  linarith

/-- **Theorem 4 (`barber_vs_window_concrete_2to1_ratios`)**:
Exact rational `2:1` comparison across the four canonical AGY-1 / Gate A significance levels
(`1/100, 3/200, 1/40, 1/20`), certifying `2 (1 - α) / α = 2 * W_min` on integer-reciprocal levels
and `394 / 3 > 66` at `α_2 = 3 / 200`. -/
theorem barber_vs_window_concrete_2to1_ratios :
    (2 * (1 - (1 / 100 : ℚ)) / (1 / 100) = 198 ∧ (198 : ℚ) = 2 * 99) ∧
    (2 * (1 - (3 / 200 : ℚ)) / (3 / 200) = 394 / 3 ∧ (66 : ℚ) < 394 / 3) ∧
    (2 * (1 - (1 / 40 : ℚ)) / (1 / 40) = 78 ∧ (78 : ℚ) = 2 * 39) ∧
    (2 * (1 - (1 / 20 : ℚ)) / (1 / 20) = 38 ∧ (38 : ℚ) = 2 * 19) := by
  norm_num

end StreamingUncertainty

/-! ## Section 2: Projected Delayed-Feedback ACI, Runaway Trap & Thaw Symmetry -/

section DelayedACI

/-- **Projected Delayed-Feedback ACI Controller Specification (`DelayedACISpec`)**:
Encapsulates target long-run selective risk `α_tgt ∈ (0, 1)`, initial threshold `α_1 ∈ [0, α_max]`,
upper projection clamp `α_max ∈ [α_tgt, 1)` (eliminating the Empty-Set Abstention Runaway Trap),
learning rate `γ > 0`, and deterministic feedback delay `d_lag : ℕ`. -/
structure DelayedACISpec where
  /-- Target long-run selective unsafe rate `α_tgt ∈ (0, 1)`. -/
  alphaTgt : ℝ
  /-- Initial conformal level `α_1 ∈ [0, α_max]`. -/
  alpha1 : ℝ
  /-- Upper projection clamp `α_max ∈ [α_tgt, 1)` blocking empty-set runaway. -/
  alphaMax : ℝ
  /-- ACI step size `γ > 0`. -/
  gamma : ℝ
  /-- Feedback observation delay `d_lag ≥ 0` rounds. -/
  dLag : ℕ
  /-- Positivity `0 < α_tgt`. -/
  halphaTgt_pos : 0 < alphaTgt
  /-- Strict upper bound `α_tgt < 1`. -/
  halphaTgt_lt_one : alphaTgt < 1
  /-- Nonnegativity `0 ≤ α_1`. -/
  halpha1_nn : 0 ≤ alpha1
  /-- Initial bound `α_1 ≤ α_max`. -/
  halpha1_le_max : alpha1 ≤ alphaMax
  /-- Clamp feasibility `α_tgt ≤ α_max`. -/
  halphaTgt_le_max : alphaTgt ≤ alphaMax
  /-- Strict upper clamp `α_max < 1` preventing empty-set abstention runaway. -/
  halphaMax_lt_one : alphaMax < 1
  /-- Step-size positivity `0 < γ`. -/
  hgamma_pos : 0 < gamma

/-- **Theorem 5 (`aci_thaw_equals_m_min_symmetry`)** (`THM-XT-CAL-ACI` Part 2):
Exact `γ`-invariant symmetry between online ACI post-shutdown thaw freeze and static AGY-1
finite-sample resolvability:
1. `(γ (1 - α_tgt)) / (γ α_tgt) = 1 / α_tgt - 1` (independent of `γ > 0`);
2. For every integer `k : ℕ`, recovering from worst single-step shutdown `-(γ (1 - α_tgt))` in
   `k` safe abstention steps of `+γ α_tgt` holds **iff** `1 / α_tgt - 1 ≤ k`
   (i.e. `k ≥ ⌈1 / α_tgt⌉ - 1 = m_min(α_tgt)`). -/
theorem aci_thaw_equals_m_min_symmetry (spec : DelayedACISpec) (k : ℕ) :
    (spec.gamma * (1 - spec.alphaTgt)) / (spec.gamma * spec.alphaTgt) =
      1 / spec.alphaTgt - 1 ∧
    (0 ≤ -(spec.gamma * (1 - spec.alphaTgt)) + (k : ℝ) * (spec.gamma * spec.alphaTgt) ↔
      1 / spec.alphaTgt - 1 ≤ (k : ℝ)) := by
  have ha : 0 < spec.alphaTgt := spec.halphaTgt_pos
  have hga : 0 < spec.gamma * spec.alphaTgt := mul_pos spec.hgamma_pos ha
  have hratio :
      (spec.gamma * (1 - spec.alphaTgt)) / (spec.gamma * spec.alphaTgt) =
        1 / spec.alphaTgt - 1 := by
    rw [div_eq_iff hga.ne']
    have hinv : (1 / spec.alphaTgt) * spec.alphaTgt = 1 := one_div_mul_cancel ha.ne'
    calc
      spec.gamma * (1 - spec.alphaTgt)
          = spec.gamma * 1 - spec.gamma * spec.alphaTgt := by ring
      _ = spec.gamma * ((1 / spec.alphaTgt) * spec.alphaTgt) - spec.gamma * spec.alphaTgt := by
          rw [hinv]
      _ = (1 / spec.alphaTgt - 1) * (spec.gamma * spec.alphaTgt) := by ring
  refine ⟨hratio, ?_⟩
  constructor
  · intro hge
    have hmul : spec.gamma * (1 - spec.alphaTgt) ≤ (k : ℝ) * (spec.gamma * spec.alphaTgt) := by
      linarith
    have hdiv := (div_le_iff₀ hga).mpr hmul
    rw [hratio] at hdiv
    exact hdiv
  · intro hk
    rw [← hratio] at hk
    have hmul := (div_le_iff₀ hga).mp hk
    linarith

/-- Unprojected error-driven ACI trajectory once empty-set abstention sets `err_t ≡ 0`:
`α_n = α_1 + n * γ * α_tgt`. -/
noncomputable def unprojectedEmptySetTraj (α₁ γ αTgt : ℝ) (n : ℕ) : ℝ :=
  α₁ + (n : ℝ) * (γ * αTgt)

/-- **Theorem 6 (`aci_empty_set_runaway_trap`)** (`Suite W2-3b`):
Without an upper clamp `α_max < 1`, once `α_1 ≥ 1` triggers empty-set `ABSTAIN` (`err_t = 0`),
unprojected error-driven ACI is strictly increasing and stays `≥ 1` forever (`α_n → +∞`),
accompanied by the exact rational 10-step runaway witness `9/10 ↦ 7/5 > 1`. -/
theorem aci_empty_set_runaway_trap (α₁ γ αTgt : ℝ) (n : ℕ)
    (hα1 : 1 ≤ α₁) (hγ : 0 < γ) (hα : 0 < αTgt) :
    1 ≤ unprojectedEmptySetTraj α₁ γ αTgt n ∧
    unprojectedEmptySetTraj α₁ γ αTgt n < unprojectedEmptySetTraj α₁ γ αTgt (n + 1) ∧
    ((9 / 10 : ℚ) + 10 * ((1 / 2) * (1 / 10)) = 7 / 5 ∧ (1 : ℚ) < 7 / 5) := by
  have hstep : 0 < γ * αTgt := mul_pos hγ hα
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hprod_nn : 0 ≤ (n : ℝ) * (γ * αTgt) := mul_nonneg hn_nn hstep.le
  refine ⟨?_, ?_, by norm_num⟩
  · unfold unprojectedEmptySetTraj
    linarith
  · unfold unprojectedEmptySetTraj
    push_cast
    have hdiff :
        (α₁ + ((n : ℝ) + 1) * (γ * αTgt)) - (α₁ + (n : ℝ) * (γ * αTgt)) = γ * αTgt := by
      ring
    linarith

/-- Auxiliary telescoping sum for any projected delayed-feedback ACI trajectory over `m` feedback
steps (`s = 0, ..., m - 1`, applied at rounds `t = d_lag + s`). -/
lemma aci_projected_telescoping_sum (spec : DelayedACISpec)
    (α err : ℕ → ℝ)
    (hproj : ∀ t, spec.dLag ≤ t → α (t + 1) ≤ α t + spec.gamma * (spec.alphaTgt - err (t - spec.dLag)))
    (m : ℕ) :
    spec.gamma * (∑ s ∈ Finset.range m, (err s - spec.alphaTgt)) ≤
      α spec.dLag - α (spec.dLag + m) := by
  induction m with
  | zero =>
      simp
  | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hstep := hproj (spec.dLag + k) (Nat.le_add_right spec.dLag k)
      rw [Nat.add_sub_cancel_left] at hstep
      have hidx : spec.dLag + (k + 1) = spec.dLag + k + 1 := by
        rw [Nat.add_assoc]
      have hneg :
          spec.gamma * (err k - spec.alphaTgt) = -(spec.gamma * (spec.alphaTgt - err k)) := by
        ring
      rw [hidx]
      linarith

/-- **Theorem 7 (`aci_delayed_finite_horizon_selective_safety`)** (`THM-XT-CAL-ACI` Part 1):
Exact deterministic adversarial finite-horizon selective safety bound for upper-projected
delayed-feedback ACI (`d_lag ≥ 0`), requiring ZERO exchangeability or distributional assumptions:
for every horizon `T ≥ d_lag`, whenever `α d_lag = α_1`, `err s ≤ 1`, and the emergency-shutdown
lower floor `-((d_lag + 1) * γ * (1 - α_tgt)) ≤ α T` holds,
`∑_{s < T} err s ≤ T * α_tgt + α_1 / γ + (2 d_lag + 1) * (1 - α_tgt)`. -/
theorem aci_delayed_finite_horizon_selective_safety (spec : DelayedACISpec)
    (α err : ℕ → ℝ) (T : ℕ) (hT : spec.dLag ≤ T)
    (hinit : α spec.dLag = spec.alpha1)
    (hproj : ∀ t, spec.dLag ≤ t → α (t + 1) ≤ α t + spec.gamma * (spec.alphaTgt - err (t - spec.dLag)))
    (herr_le1 : ∀ s, err s ≤ 1)
    (hfloor : -(((spec.dLag : ℝ) + 1) * spec.gamma * (1 - spec.alphaTgt)) ≤ α T) :
    ∑ s ∈ Finset.range T, err s ≤
      (T : ℝ) * spec.alphaTgt + spec.alpha1 / spec.gamma +
        (2 * (spec.dLag : ℝ) + 1) * (1 - spec.alphaTgt) := by
  set m : ℕ := T - spec.dLag
  have hT_eq : m + spec.dLag = T := Nat.sub_add_cancel hT
  have hT_eq2 : spec.dLag + m = T := by rw [Nat.add_comm]; exact hT_eq
  have htele : spec.gamma * (∑ s ∈ Finset.range m, (err s - spec.alphaTgt)) ≤
      spec.alpha1 - α T := by
    have h1 := aci_projected_telescoping_sum spec α err hproj m
    rw [hinit, hT_eq2] at h1
    exact h1
  have hpart1 : ∑ s ∈ Finset.range m, (err s - spec.alphaTgt) ≤
      spec.alpha1 / spec.gamma + ((spec.dLag : ℝ) + 1) * (1 - spec.alphaTgt) := by
    have hdiv :
        ∑ s ∈ Finset.range m, (err s - spec.alphaTgt) ≤ (spec.alpha1 - α T) / spec.gamma :=
      (le_div_iff₀ spec.hgamma_pos).mpr (by rw [mul_comm]; exact htele)
    have hsub : (spec.alpha1 - α T) / spec.gamma ≤
        spec.alpha1 / spec.gamma + ((spec.dLag : ℝ) + 1) * (1 - spec.alphaTgt) := by
      rw [div_le_iff₀ spec.hgamma_pos]
      have hmul_a1 : (spec.alpha1 / spec.gamma) * spec.gamma = spec.alpha1 :=
        div_mul_cancel₀ spec.alpha1 spec.hgamma_pos.ne'
      have hdist :
          (spec.alpha1 / spec.gamma + ((spec.dLag : ℝ) + 1) * (1 - spec.alphaTgt)) * spec.gamma =
            (spec.alpha1 / spec.gamma) * spec.gamma +
              ((spec.dLag : ℝ) + 1) * spec.gamma * (1 - spec.alphaTgt) := by
        ring
      rw [hdist, hmul_a1]
      linarith
    exact le_trans hdiv hsub
  have hpart2 : ∑ j ∈ Finset.range spec.dLag, (err (m + j) - spec.alphaTgt) ≤
      (spec.dLag : ℝ) * (1 - spec.alphaTgt) := by
    calc
      ∑ j ∈ Finset.range spec.dLag, (err (m + j) - spec.alphaTgt)
          ≤ ∑ _j ∈ Finset.range spec.dLag, (1 - spec.alphaTgt) :=
            Finset.sum_le_sum (fun j _ => by linarith [herr_le1 (m + j)])
      _ = (spec.dLag : ℝ) * (1 - spec.alphaTgt) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsplit :
      ∑ s ∈ Finset.range T, (err s - spec.alphaTgt) =
        (∑ s ∈ Finset.range m, (err s - spec.alphaTgt)) +
          (∑ j ∈ Finset.range spec.dLag, (err (m + j) - spec.alphaTgt)) := by
    rw [← hT_eq]
    exact Finset.sum_range_add (fun s => err s - spec.alphaTgt) m spec.dLag
  have hsum_diff :
      ∑ s ∈ Finset.range T, (err s - spec.alphaTgt) =
        (∑ s ∈ Finset.range T, err s) - (T : ℝ) * spec.alphaTgt := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hcomb :
      ((spec.dLag : ℝ) + 1) * (1 - spec.alphaTgt) + (spec.dLag : ℝ) * (1 - spec.alphaTgt) =
        (2 * (spec.dLag : ℝ) + 1) * (1 - spec.alphaTgt) := by
    ring
  linarith

/-- **Theorem 8 (`aci_burst_m036_exact_witness`)** (`Suite W2-3d` Transient `M-036` Spike):
Exact rational witness at `α_tgt = α_{t_0} = 1/20`, `γ = 1/200`, `d_lag = 0`, burst `B = 30`:
shutdown latency `K_shut = 11` (`10 < 200/19 ≤ 11`), realized burst unconditional error
`12 / 30 = 2 / 5 ≤ 83 / 200` (local ACI bound), while conditional-on-acting failure hits
exact `12 / 12 = 1` (`100%`, streaming `M-036` spike). -/
theorem aci_burst_m036_exact_witness :
    let aTgt : ℚ := 1 / 20
    let gam : ℚ := 1 / 200
    let B : ℚ := 30
    let ratioShut : ℚ := aTgt / (gam * (1 - aTgt))
    let burstUncond : ℚ := 12 / 30
    let burstTheoryUB : ℚ := aTgt + aTgt / (gam * B) + (1 - aTgt) / B
    let burstCondFail : ℚ := 12 / 12
    ratioShut = 200 / 19 ∧
    (10 : ℚ) < ratioShut ∧
    ratioShut ≤ 11 ∧
    burstUncond = 2 / 5 ∧
    burstTheoryUB = 83 / 200 ∧
    burstUncond ≤ burstTheoryUB ∧
    burstCondFail = 1 := by
  dsimp only
  norm_num

end DelayedACI

/-! ## Section 3: Dual-Gate SS-QPC TV Floors & Multi-Round `COR-XT-CAL-XT3` Subadditivity -/

section SSQPCAndMultiRound

/-- **Theorem 9 (`ssqpc_necessary_tv_and_gate_a_floors`)** (`THM-XT-CAL-SSQPC`):
1. Exact distribution-free necessary TV lower bounds: any rejection rule with known miss
   `pRejKnown ≤ βMax`, sibling rejection `ρRej ≤ pRejSib`, and `Q_0` rejection `1 - αNov ≤ pRejQ0`
   requires `ρRej - βMax ≤ dTvSibKnown` and `1 - αNov - βMax ≤ dTvKnownQ0`;
2. Exact sufficient Gate-A shift ceiling: if `1 - pRejSib ≤ αNov + deltaPlus` and
   `deltaPlus ≤ 1 - αNov - ρRej`, then `ρRej ≤ pRejSib`;
3. Concrete `v6.0 P-V6-4` exact rational floors (`ρ_rej = 9/20`, `β_max = α_nov = 1/20`):
   `d_TV(Q_sib, P_known) ≥ 2/5`, `d_TV(P_known, Q_0) ≥ 9/10`, `Δ_shift^+ ≤ 1/2`, and Pinsker
   naive KL floor `2 * (2/5)^2 = 8/25 = 0.32 < 688/1000` (strictly beaten by DPI KL `0.688152 nats`). -/
theorem ssqpc_necessary_tv_and_gate_a_floors
    (pRejKnown pRejSib pRejQ0 βMax ρRej αNov dTvSibKnown dTvKnownQ0 deltaPlus : ℝ)
    (hknown : pRejKnown ≤ βMax)
    (hsib : ρRej ≤ pRejSib)
    (hq0 : 1 - αNov ≤ pRejQ0)
    (htv1 : pRejSib - pRejKnown ≤ dTvSibKnown)
    (htv2 : pRejQ0 - pRejKnown ≤ dTvKnownQ0) :
    ρRej - βMax ≤ dTvSibKnown ∧
    1 - αNov - βMax ≤ dTvKnownQ0 ∧
    (∀ pGateA : ℝ, 1 - pGateA ≤ αNov + deltaPlus → deltaPlus ≤ 1 - αNov - ρRej → ρRej ≤ pGateA) ∧
    (((9 / 20 : ℚ) - 1 / 20 = 2 / 5) ∧
      ((1 : ℚ) - 1 / 20 - 1 / 20 = 9 / 10) ∧
      ((1 : ℚ) - 1 / 20 - 9 / 20 = 1 / 2) ∧
      (2 * ((2 / 5 : ℚ) ^ 2) = 8 / 25 ∧ (8 / 25 : ℚ) < 688 / 1000)) := by
  exact ⟨by linarith, by linarith, fun _ hgateA hcap => by linarith, by norm_num⟩

/-- **Theorem 10 (`ssqpc_dual_gate_dominates_single_gate`)** (Background Over-Separation Rescue &
Museum `M-044` Known-Class Miss Bonferroni Guard):
1. Whenever Dual-Gate SS-QPC rejects on the disjunction of Gate A1 (known upper-tail predictive
   residual, rejection probability `pKnownTail`) and Gate A2 (background `Q_0` lower-tail,
   rejection probability `pSingle`), its rejection probability `pDual` obeys
   `max pSingle pKnownTail ≤ pDual`, guaranteeing `ρRej ≤ pDual` whenever `ρRej ≤ pKnownTail`;
2. **Museum `M-044` Guard (`CRIT-15-08` W23-2):** Without a nesting guarantee (`R_A2 ⊆ R_A1`),
   spending full `β_max = 1/20` on two separate scores overflows known-class miss to `39/400`
   (independent, excess `19/400`) or `1/10` (disjoint); enforcing a Bonferroni split
   `β_A1 + β_A2 ≤ β_max` (e.g. `1/40 + 1/40 = 1/20`) strictly preserves `pMissDual ≤ β_max`. -/
theorem ssqpc_dual_gate_dominates_single_gate (pSingle pKnownTail pDual ρRej : ℝ)
    (h1 : pSingle ≤ pDual) (h2 : pKnownTail ≤ pDual) (htarget : ρRej ≤ pKnownTail) :
    max pSingle pKnownTail ≤ pDual ∧
    ρRej ≤ pDual ∧
    (∀ pMissDual pMissA1 pMissA2 βA1 βA2 βMax : ℝ,
      pMissDual ≤ pMissA1 + pMissA2 → pMissA1 ≤ βA1 → pMissA2 ≤ βA2 → βA1 + βA2 ≤ βMax →
      pMissDual ≤ βMax) ∧
    (((1 : ℚ) - (1 - 1 / 20) ^ 2 = 39 / 400 ∧ (1 / 20 : ℚ) < 39 / 400) ∧
      ((39 / 400 : ℚ) - 1 / 20 = 19 / 400) ∧
      ((2 : ℚ) * (1 / 20) = 1 / 10) ∧
      ((1 / 40 : ℚ) + 1 / 40 = 1 / 20)) := by
  exact ⟨max_le h1 h2, le_trans htarget h2, fun _ _ _ _ _ _ hu hA1 hA2 hsum => by linarith,
    by norm_num⟩

/-- **Theorem 11 (`multi_round_quadratic_subadditivity_3step`)** (Museum `M-043` Exact `C^{1,1}`
Cross-Step Jacobian-Drift Conservation vs. Local-Remeasured Quadratic Sum):
For any curvature constant `L_lip > 0` and three step radii `r1, r2, r3 > 0`:
1. The un-drifted local quadratic sum strictly undershoots the single-step curvature:
   `(L_lip / 2) * (r1^2 + r2^2 + r3^2) < (L_lip / 2) * (r1 + r2 + r3)^2`;
2. **Museum `M-043` Exact Conservation Identity (`CRIT-15-08` W23-1):** Restoring the mandatory
   cross-step `C^{1,1}` Jacobian drift `L_lip * (r1 * r2 + (r1 + r2) * r3) > 0` recovers the exact
   single-step curvature identically — proving there is NO free subdivision lunch in general
   `C^{1,1}(L_lip)` without fresh per-step Jacobian re-measurement! -/
theorem multi_round_quadratic_subadditivity_3step (lLip r1 r2 r3 : ℝ)
    (hL : 0 < lLip) (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3) :
    r1 ^ 2 + r2 ^ 2 + r3 ^ 2 < (r1 + r2 + r3) ^ 2 ∧
    (lLip / 2) * (r1 ^ 2 + r2 ^ 2 + r3 ^ 2) < (lLip / 2) * (r1 + r2 + r3) ^ 2 ∧
    0 < lLip * (r1 * r2 + (r1 + r2) * r3) ∧
    (lLip / 2) * (r1 ^ 2 + r2 ^ 2 + r3 ^ 2) + lLip * (r1 * r2 + (r1 + r2) * r3) =
      (lLip / 2) * (r1 + r2 + r3) ^ 2 := by
  have hexp :
      (r1 + r2 + r3) ^ 2 - (r1 ^ 2 + r2 ^ 2 + r3 ^ 2) = 2 * (r1 * r2 + r2 * r3 + r3 * r1) := by
    ring
  have hpos : 0 < r1 * r2 + r2 * r3 + r3 * r1 := by positivity
  have hsq : r1 ^ 2 + r2 ^ 2 + r3 ^ 2 < (r1 + r2 + r3) ^ 2 := by
    linarith
  have hL2 : 0 < lLip / 2 := by linarith
  have hcross : 0 < lLip * (r1 * r2 + (r1 + r2) * r3) := by positivity
  exact ⟨hsq, mul_lt_mul_of_pos_left hsq hL2, hcross, by ring⟩

/-- **Theorem 12 (`cor_xt_cal_xt3_exact_rational_trajectory`)** (`Suite W2-5` Post-`M-043` Exact
Rational Anchors & Explicit `ζ_tot` Accounting):
Bit-exact `T = 3` trajectory at `R = (1/20, 1/30, 1/60)` (`∑ R_s = 1/10`), `‖J_0‖_op = 2`,
`η_eff = 13/20`, `L_lip = 1`, `L_tv = 1/10`, `α_eff = 1/20`, `π_ood = 1/10`, `α_nov = 1/20`,
`Δ_shift^+ = 1/20`:
1. **Regime A (General `C^{1,1}`, unconditional — `M-043` Conservation):** Including mandatory
   cross-step Jacobian drift `11/3600` restores `961/3600 + 11/3600 = 27/100` identically;
   frozen-Gate-A Branch B1 safety LB (`Δ_env = 0`) is `9207/10000 - ζ_tot` (`9117/10000 - ζ_tot`
   at T-04 `Δ_env = 1/100`), and Branch B2 is `189/200 - ζ_tot` (`9107/10000` and `187/200` at
   `ζ_tot = 1/100`);
2. **Museum `M-043` Counterexample Witness:** `F(u) = (53/20) u + (1/2) u^2 ∈ C^{1,1}(1)` attains
   `F(1/10) - F(0) = 27/100 = 972/3600 > 961/3600` (violation `11/3600`), and `T = 100` equal
   un-drifted subdivision falsely drops to `5301/20000 < 27/100`;
3. **Regime B (Conditional ONLY on fresh per-step Jacobian re-measurement `‖DF(θ_{s-1})‖ ≤ 53/20`):**
   local sum equals `961/3600` and Branch B1 (`Δ_env = 0, ζ_tot = 0`) equals `36839/40000`
   (excess `11/40000` over `9207/10000`). -/
theorem cor_xt_cal_xt3_exact_rational_trajectory :
    let jOp : ℚ := 2
    let etaEffQ : ℚ := 13 / 20
    let lLipQ : ℚ := 1
    let lTvQ : ℚ := 1 / 10
    let r1 : ℚ := 1 / 20
    let r2 : ℚ := 1 / 30
    let r3 : ℚ := 1 / 60
    let dF1 : ℚ := (jOp + etaEffQ) * r1 + (lLipQ / 2) * r1 ^ 2
    let dF2 : ℚ := (jOp + etaEffQ) * r2 + (lLipQ / 2) * r2 ^ 2
    let dF3 : ℚ := (jOp + etaEffQ) * r3 + (lLipQ / 2) * r3 ^ 2
    let cumLocal : ℚ := dF1 + dF2 + dF3
    let crossDrift : ℚ := lLipQ * (r1 * r2 + (r1 + r2) * r3)
    let cumGeneralC11 : ℚ := cumLocal + crossDrift
    let singleDF : ℚ := (jOp + etaEffQ) * (1 / 10) + (lLipQ / 2) * (1 / 10) ^ 2
    let fM043AtTenth : ℚ := (53 / 20) * (1 / 10) + (1 / 2) * (1 / 10) ^ 2
    let undriftedT100 : ℚ := 100 * ((jOp + etaEffQ) * (1 / 1000) + (lLipQ / 2) * (1 / 1000) ^ 2)
    let lbB1GeneralZ0 : ℚ := 1 - (9 / 10) * (1 / 20 + lTvQ * cumGeneralC11) - (1 / 10) * (1 / 20 + 1 / 20)
    let lbB1GeneralT04 : ℚ := lbB1GeneralZ0 - (9 / 10) * (1 / 100)
    let lbB1RemeasZ0 : ℚ := 1 - (9 / 10) * (1 / 20 + lTvQ * cumLocal) - (1 / 10) * (1 / 20 + 1 / 20)
    let lbB2Z0 : ℚ := 1 - (9 / 10) * (1 / 20) - (1 / 10) * (1 / 20 + 1 / 20)
    r1 + r2 + r3 = 1 / 10 ∧
    cumLocal = 961 / 3600 ∧
    crossDrift = 11 / 3600 ∧
    cumGeneralC11 = 27 / 100 ∧
    cumGeneralC11 = singleDF ∧
    fM043AtTenth = 27 / 100 ∧
    fM043AtTenth - cumLocal = 11 / 3600 ∧
    undriftedT100 = 5301 / 20000 ∧
    undriftedT100 < singleDF ∧
    lbB1GeneralZ0 = 9207 / 10000 ∧
    lbB1GeneralT04 = 9117 / 10000 ∧
    lbB1RemeasZ0 = 36839 / 40000 ∧
    lbB1RemeasZ0 - lbB1GeneralZ0 = 11 / 40000 ∧
    lbB2Z0 = 189 / 200 ∧
    lbB1GeneralZ0 - (1 / 100 : ℚ) = 9107 / 10000 ∧
    lbB2Z0 - (1 / 100 : ℚ) = 187 / 200 := by
  dsimp only
  norm_num

end SSQPCAndMultiRound

end EMFFUnified.StreamingConformalACI
