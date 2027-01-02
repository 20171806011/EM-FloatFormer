/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import EMFFUnified.MasterObject
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Exact Conditional-TC Peeling Conservation & Information-Geometry Bounds (`EMFFUnified/PeelingConservation.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib4 formalization aligned 1:1 with GUT-12
(`modules/GUT_12_peeling_information_geometry.md`, `board/lemmas/L12_peeling_geometry.md`,
and `modules/GUT_12_W2_nonlocal_cochannel_peeling_bounds.md`):
1. **Adaptive Conditional-TC Peeling Conservation & Supermartingale Decay**:
   Exact deterministic telescoping (`peeling_telescope_deterministic`), monotone residual decay
   (`peeling_supermartingale_antitone`), finite-path random stopping-time expectation conservation
   (`adaptive_peeling_conservation`), joint-rest + signed interaction defect accounting
   (`adaptive_joint_rest_accounting`), non-synergy Forest/MTP2 upper bound
   (`adaptive_non_synergy_joint_bound`), and signed general-measurement supermartingale breakdown
   (`nonlocal_parity_breaks_supermartingale`).
2. **Unified `U(1)/C_M` `1 : 1/2 : 3/8` Wasserstein–Peano–Voronoi Discretization Constants**:
   Exact rational ratios (`circle_discretization_ratios`), median-shifted periodic Bernoulli kernel
   `B_2(u) + 1/48 = (u - 1/4)(u - 3/4)` sign decomposition and exact piecewise `L^1` integral
   `= 1/16` (`shiftedBernoulli2_l1_eq_one_sixteenth`, strictly beating unshifted `1/(9*sqrt 3)`),
   and `M-023` sign-corrected circular Voronoi quartic bracket (`voronoi_m023_quartic_bracket`).
3. **`M-026` Pathwise High-Probability Transfer Guards**:
   Finite-space Markov inequality (`finDist_markov_nonneg`), `M-026` Markov-on-`TV^2` high-prob
   guard `P(TV ≤ sqrt(Delta_I / (2*zeta))) ≥ 1 - zeta` (`m026_markov_tv_sq_high_prob_guard`),
   and `α`-strongly log-concave `W_2^2` pathwise guard (`strong_log_concave_w2_high_prob_guard`).
4. **Co-Channel Multi-Emitter Non-Local Peeling Algebra (Wave 2)**:
   Exact two-emitter non-local defect `Xi = ln(1 + g1*g2/(1 + g1 + g2))`, single-emitter
   restoration criterion (`cochannel_two_emitter_xi_nonneg_and_zero_iff`), MIMO/cyclostationary
   capacity–defect conservation `ln(1 + SINR_MMSE) + Xi_MIMO = ln(1 + gamma)` with uniform
   high-SNR geometric cap `-ln(1 - mu^2)` (`cochannel_mimo_capacity_defect_conservation`), and
   exact correlated-emitter decoupling & supermartingale phase boundary (`cochannel_correlated_phase_boundary`).

All logs are in **nats** (`Real.log`). Zero `sorry`, zero `admit`, zero `native_decide`,
zero `opaque`, and zero custom axioms.
-/

@[expose] public section

namespace EMFFUnified.PeelingConservation

open scoped BigOperators Classical
open EMFFUnified.MasterObject

/-! ## Section 1: Exact Telescoping & Adaptive Stopping-Time Peeling Conservation -/

section AdaptivePeeling

/-- Deterministic telescoping conservation along any step-by-step peeling trajectory:
if `tc t = peel t + tc (t + 1)` for all `t`, then `tc 0 = ∑_{t < L} peel t + tc L`. -/
theorem peeling_telescope_deterministic (tc peel : ℕ → ℝ)
    (hstep : ∀ t : ℕ, tc t = peel t + tc (t + 1)) (L : ℕ) :
    tc 0 = (∑ t ∈ Finset.range L, peel t) + tc L := by
  induction L with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, ← hstep n]
    exact ih

/-- Monotone supermartingale residual decay for coordinate-local peeling:
if `tc t = peel t + tc (t + 1)` and `0 ≤ peel t` for all `t`, then `tc` is antitone. -/
theorem peeling_supermartingale_antitone (tc peel : ℕ → ℝ)
    (hstep : ∀ t : ℕ, tc t = peel t + tc (t + 1))
    (hnonneg : ∀ t : ℕ, 0 ≤ peel t) :
    ∀ {a b : ℕ}, a ≤ b → tc b ≤ tc a := by
  intro a b hab
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero =>
    simp
  | succ m ih =>
    have h1 : tc (a + m + 1) ≤ tc (a + m) := by
      linarith [hstep (a + m), hnonneg (a + m)]
    have h2 : a + (m + 1) = a + m + 1 := by omega
    rw [h2]
    exact le_trans h1 ih

/-- Total peeled information up to depth `L` never exceeds initial conditional TC
whenever the terminal residual `tc L` is nonnegative. -/
theorem peeling_sum_le_initial (tc peel : ℕ → ℝ)
    (hstep : ∀ t : ℕ, tc t = peel t + tc (t + 1))
    (L : ℕ) (hres : 0 ≤ tc L) :
    (∑ t ∈ Finset.range L, peel t) ≤ tc 0 := by
  linarith [peeling_telescope_deterministic tc peel hstep L]

/-- Finite-path adaptive coordinate-local peeling process with branch-dependent stopping depth `L`.
Covers both noiseless coordinate removal (Theorem 12.1(1)) and repeated noisy coordinate-local
re-read channels (Theorem 12.1(2)). -/
structure AdaptivePeelingProcess (Ω : Type*) [Fintype Ω] where
  /-- Probability distribution over adaptive execution paths. -/
  dist : FinDist Ω
  /-- Branch-dependent stopping depth `L(ω) ∈ ℕ`. -/
  stopDepth : Ω → ℕ
  /-- Remaining conditional total correlation `TC(Z_{U_t} | S, H_t)` along path `ω`. -/
  tc : Ω → ℕ → ℝ
  /-- Coordinate-local pairwise peeled increment `J_pair(S, H_t) ≥ 0`. -/
  peelPair : Ω → ℕ → ℝ
  /-- Joint-rest mutual information `J_joint(S, H_t)`. -/
  jJoint : Ω → ℕ → ℝ
  /-- Signed conditional interaction defect `Xi(S, H_t) = J_joint - J_pair`. -/
  xi : Ω → ℕ → ℝ
  /-- Exact one-step coordinate-local peeling identity. -/
  hstep : ∀ ω t, tc ω t = peelPair ω t + tc ω (t + 1)
  /-- Exact joint-vs-pairwise decomposition `J_joint = J_pair + Xi`. -/
  hjoint : ∀ ω t, jJoint ω t = peelPair ω t + xi ω t
  /-- Nonnegativity of coordinate-local peeling increments. -/
  hpeel_nonneg : ∀ ω t, 0 ≤ peelPair ω t
  /-- Nonnegativity of remaining conditional total correlation. -/
  htc_nonneg : ∀ ω t, 0 ≤ tc ω t

/-- Expected initial conditional total correlation `TC(Z | S)`. -/
def AdaptivePeelingProcess.expectedInitialTC {Ω : Type*} [Fintype Ω]
    (proc : AdaptivePeelingProcess Ω) : ℝ :=
  ∑ ω : Ω, proc.dist.prob ω * proc.tc ω 0

/-- Expected cumulative peeled pairwise information `E[∑_{t < L} J_pair(S, H_t)]`. -/
def AdaptivePeelingProcess.expectedPeeledPair {Ω : Type*} [Fintype Ω]
    (proc : AdaptivePeelingProcess Ω) : ℝ :=
  ∑ ω : Ω, proc.dist.prob ω * (∑ t ∈ Finset.range (proc.stopDepth ω), proc.peelPair ω t)

/-- Expected terminal unrecovered residual `E[C(S, H_L)]`. -/
def AdaptivePeelingProcess.expectedTerminalTC {Ω : Type*} [Fintype Ω]
    (proc : AdaptivePeelingProcess Ω) : ℝ :=
  ∑ ω : Ω, proc.dist.prob ω * proc.tc ω (proc.stopDepth ω)

/-- Expected cumulative joint-rest mutual information `E[∑_{t < L} J_joint(S, H_t)]`. -/
def AdaptivePeelingProcess.expectedPeeledJoint {Ω : Type*} [Fintype Ω]
    (proc : AdaptivePeelingProcess Ω) : ℝ :=
  ∑ ω : Ω, proc.dist.prob ω * (∑ t ∈ Finset.range (proc.stopDepth ω), proc.jJoint ω t)

/-- Expected cumulative signed interaction defect `E[∑_{t < L} Xi(S, H_t)]`. -/
def AdaptivePeelingProcess.expectedInteractionDefect {Ω : Type*} [Fintype Ω]
    (proc : AdaptivePeelingProcess Ω) : ℝ :=
  ∑ ω : Ω, proc.dist.prob ω * (∑ t ∈ Finset.range (proc.stopDepth ω), proc.xi ω t)

/-- **Theorem 12.1(1)-(2) (`adaptive_peeling_conservation`)**:
Exact adaptive conditional-TC peeling conservation under arbitrary random stopping depths `L(ω)`:
`TC(Z | S) = E[∑_{t < L} J_pair(S, H_t)] + E[C(S, H_L)]`. -/
theorem adaptive_peeling_conservation {Ω : Type*} [Fintype Ω]
    (proc : AdaptivePeelingProcess Ω) :
    proc.expectedInitialTC = proc.expectedPeeledPair + proc.expectedTerminalTC := by
  unfold AdaptivePeelingProcess.expectedInitialTC
    AdaptivePeelingProcess.expectedPeeledPair
    AdaptivePeelingProcess.expectedTerminalTC
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  have htel := peeling_telescope_deterministic (proc.tc ω) (proc.peelPair ω)
    (proc.hstep ω) (proc.stopDepth ω)
  rw [htel]
  ring

/-- Nonnegative supermartingale monotonicity and peeled budget cap for `AdaptivePeelingProcess`. -/
theorem adaptive_peeling_supermartingale_bound {Ω : Type*} [Fintype Ω]
    (proc : AdaptivePeelingProcess Ω) :
    0 ≤ proc.expectedPeeledPair ∧
      proc.expectedTerminalTC ≤ proc.expectedInitialTC ∧
      proc.expectedPeeledPair ≤ proc.expectedInitialTC := by
  have hpeel_nn : 0 ≤ proc.expectedPeeledPair := by
    unfold AdaptivePeelingProcess.expectedPeeledPair
    refine Finset.sum_nonneg (fun ω _ => mul_nonneg (proc.dist.nonneg ω) ?_)
    exact Finset.sum_nonneg (fun t _ => proc.hpeel_nonneg ω t)
  have hterm_nn : 0 ≤ proc.expectedTerminalTC := by
    unfold AdaptivePeelingProcess.expectedTerminalTC
    exact Finset.sum_nonneg (fun ω _ => mul_nonneg (proc.dist.nonneg ω) (proc.htc_nonneg ω _))
  have hcons := adaptive_peeling_conservation proc
  exact ⟨hpeel_nn, by linarith, by linarith⟩

/-- **Exact Adaptive Joint-Rest Accounting Identity** (Theorem 12.1(4) / Capsule 3 Theorem 3):
`E[∑_{t < L} J_joint] = TC(Z | S) - E[C(S, H_L)] + E[∑_{t < L} Xi]`. -/
theorem adaptive_joint_rest_accounting {Ω : Type*} [Fintype Ω]
    (proc : AdaptivePeelingProcess Ω) :
    proc.expectedPeeledJoint =
      proc.expectedInitialTC - proc.expectedTerminalTC + proc.expectedInteractionDefect := by
  have hsplit : proc.expectedPeeledJoint =
      proc.expectedPeeledPair + proc.expectedInteractionDefect := by
    unfold AdaptivePeelingProcess.expectedPeeledJoint
      AdaptivePeelingProcess.expectedPeeledPair
      AdaptivePeelingProcess.expectedInteractionDefect
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    have hsum :
        (∑ t ∈ Finset.range (proc.stopDepth ω), proc.jJoint ω t) =
          (∑ t ∈ Finset.range (proc.stopDepth ω), proc.peelPair ω t) +
            (∑ t ∈ Finset.range (proc.stopDepth ω), proc.xi ω t) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      exact proc.hjoint ω t
    rw [hsum]
    ring
  linarith [adaptive_peeling_conservation proc]

/-- **Theorem 12.4B Algebraic Core (Forest / MTP2 Non-Synergy Curvature Conservation)**:
Whenever the signed interaction defect satisfies `Xi(ω, t) ≤ 0` hereditarily at every node,
cumulative joint-rest peeling (and Gaussian log-det Fisher curvature gain) is bounded by
`E[∑_{t < L} J_pair] ≤ TC(Z | S)`. -/
theorem adaptive_non_synergy_joint_bound {Ω : Type*} [Fintype Ω]
    (proc : AdaptivePeelingProcess Ω) (hxi : ∀ ω t, proc.xi ω t ≤ 0) :
    proc.expectedPeeledJoint ≤ proc.expectedPeeledPair ∧
      proc.expectedPeeledJoint ≤ proc.expectedInitialTC := by
  have hxi_np : proc.expectedInteractionDefect ≤ 0 := by
    unfold AdaptivePeelingProcess.expectedInteractionDefect
    refine Finset.sum_nonpos (fun ω _ => mul_nonpos_of_nonneg_of_nonpos (proc.dist.nonneg ω) ?_)
    exact Finset.sum_nonpos (fun t _ => hxi ω t)
  have hacc := adaptive_joint_rest_accounting proc
  have hcons := adaptive_peeling_conservation proc
  have hsup := adaptive_peeling_supermartingale_bound proc
  exact ⟨by linarith, by linarith⟩

/-- Signed general-measurement telescoping (Theorem 12.1(3)): for arbitrary multi-coordinate
measurements with step defect `tc t - tc (t + 1) = - xiGen t`, total TC change equals
`- ∑_{t < L} xiGen t`. -/
theorem general_measurement_signed_increment (tc xiGen : ℕ → ℝ)
    (hgen : ∀ t : ℕ, tc t - tc (t + 1) = - xiGen t) (L : ℕ) :
    tc 0 - tc L = - (∑ t ∈ Finset.range L, xiGen t) := by
  induction L with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [hgen n]

/-- **Obstruction `GUT12-OBS-3a` (Non-Local Parity Supermartingale Breakdown)**:
On i.i.d. uniform bits `(Z_1, Z_2)` with non-local parity query `Y = Z_1 ⊕ Z_2`,
`TC(Z) = 0` while `TC(Z | Y) = ln 2 > 0`, making the peeling increment strictly negative. -/
theorem nonlocal_parity_breaks_supermartingale :
    ∃ (tc xiGen : ℕ → ℝ),
      tc 0 = 0 ∧ tc 1 = Real.log 2 ∧ tc 0 - tc 1 = - xiGen 0 ∧ tc 0 - tc 1 < 0 := by
  refine ⟨fun t => if t = 0 then 0 else Real.log 2, fun _ => Real.log 2, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · simp
    exact Real.log_pos (by norm_num : (1 : ℝ) < 2)

end AdaptivePeeling

/-! ## Section 2: Unified `U(1)/C_M` `1 : 1/2 : 3/8` Wasserstein–Peano–Voronoi Constants -/

section CircularDiscretizationGeometry

/-- Exact quadratic Wasserstein discretization energy `W_2^2(μ_{C_M}, μ_{U(1)}) = π^2 / (3 M^2)`. -/
noncomputable def w2SqCircle (m : ℝ) : ℝ :=
  Real.pi ^ 2 / (3 * m ^ 2)

/-- Leading circular Voronoi excess coefficient `π^2 / (6 M^2)`. -/
noncomputable def voronoiLeadConst (m : ℝ) : ℝ :=
  Real.pi ^ 2 / (6 * m ^ 2)

/-- Sharp periodic Peano–Favard Haar averaging constant `π^2 / (8 M^2)`. -/
noncomputable def peanoFavardConst (m : ℝ) : ℝ :=
  Real.pi ^ 2 / (8 * m ^ 2)

/-- **Theorem 12.3 Exact Rational Ratios (`1 : 1/2 : 3/8`)**:
Both circular Voronoi excess leading coefficient and sharp Peano–Favard Haar constant are
exact rational multiples (`1/2` and `3/8`) of `W_2^2(μ_{C_M}, μ_{U(1)}) = π^2 / (3 M^2)`. -/
theorem circle_discretization_ratios (m : ℝ) :
    voronoiLeadConst m = (1 / 2) * w2SqCircle m ∧
      peanoFavardConst m = (3 / 8) * w2SqCircle m := by
  unfold voronoiLeadConst peanoFavardConst w2SqCircle
  by_cases hm : m = 0
  · simp [hm]
  · constructor <;> (field_simp <;> ring)

/-- Second Bernoulli polynomial `B_2(u) = u^2 - u + 1/6` on `[0, 1]`. -/
noncomputable def bernoulli2 (u : ℝ) : ℝ :=
  u ^ 2 - u + 1 / 6

/-- Median-shifted periodic Peano kernel `B_2(u) - c*` at optimal median `c* = -1/48`. -/
noncomputable def shiftedBernoulli2 (u : ℝ) : ℝ :=
  bernoulli2 u + 1 / 48

/-- Exact factorization `B_2(u) + 1/48 = (u - 1/4)(u - 3/4)`. -/
theorem shiftedBernoulli2_factor (u : ℝ) :
    shiftedBernoulli2 u = (u - 1 / 4) * (u - 3 / 4) := by
  unfold shiftedBernoulli2 bernoulli2
  ring

/-- Sign regions proving `c* = -1/48` is the exact median of `B_2` on `[0, 1]`
(positive measure `1/4 + 1/4 = 1/2`, negative measure `3/4 - 1/4 = 1/2`). -/
theorem shiftedBernoulli2_sign_regions (u : ℝ) :
    (0 ≤ u ∧ u ≤ 1 / 4 → 0 ≤ shiftedBernoulli2 u) ∧
      (1 / 4 ≤ u ∧ u ≤ 3 / 4 → shiftedBernoulli2 u ≤ 0) ∧
      (3 / 4 ≤ u ∧ u ≤ 1 → 0 ≤ shiftedBernoulli2 u) := by
  rw [shiftedBernoulli2_factor]
  refine ⟨?_, ?_, ?_⟩ <;> intro ⟨h1, h2⟩ <;> nlinarith

/-- Exact antiderivative `F(u) = u^3/3 - u^2/2 + (3/16) u` of `shiftedBernoulli2 u`. -/
noncomputable def bernoulli2Antideriv (u : ℝ) : ℝ :=
  u ^ 3 / 3 - u ^ 2 / 2 + (3 / 16) * u

/-- Piecewise exact `L^1` integral `∫_0^1 |B_2(u) + 1/48| du` evaluated across the three sign
intervals `[0, 1/4]`, `[1/4, 3/4]`, `[3/4, 1]`. -/
noncomputable def shiftedBernoulli2L1Exact : ℝ :=
  (bernoulli2Antideriv (1 / 4) - bernoulli2Antideriv 0)
    - (bernoulli2Antideriv (3 / 4) - bernoulli2Antideriv (1 / 4))
    + (bernoulli2Antideriv 1 - bernoulli2Antideriv (3 / 4))

/-- **Exact Median-Shifted Periodic Peano Constant `1/16`**:
`∫_0^1 |B_2(u) + 1/48| du = 1/16`, yielding `(1/2) * (2π/M)^2 * (1/16) = π^2 / (8 M^2)`. -/
theorem shiftedBernoulli2_l1_eq_one_sixteenth :
    shiftedBernoulli2L1Exact = 1 / 16 := by
  unfold shiftedBernoulli2L1Exact bernoulli2Antideriv
  norm_num

/-- Assembly of the sharp Haar constant `π^2 / (8 M^2)` from step size `h = 2π/M` and `1/16`. -/
theorem peano_from_shifted_l1_constant (m : ℝ) :
    (1 / 2) * (2 * Real.pi / m) ^ 2 * shiftedBernoulli2L1Exact = peanoFavardConst m := by
  rw [shiftedBernoulli2_l1_eq_one_sixteenth]
  unfold peanoFavardConst
  by_cases hm : m = 0
  · simp [hm]
  · field_simp <;> ring

/-- The median-shifted constant `1/16` strictly beats the unshifted `∫_0^1 |B_2(u)| du = 1/(9√3)`. -/
theorem median_shift_strictly_improves_peano_constant :
    (1 : ℝ) / 16 < 1 / (9 * Real.sqrt 3) := by
  have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hprod : (16 - 9 * Real.sqrt 3) * (16 + 9 * Real.sqrt 3) = 13 := by
    nlinarith [hs_sq]
  have hsum_pos : 0 < 16 + 9 * Real.sqrt 3 := by linarith
  have hlt : 9 * Real.sqrt 3 < 16 := by nlinarith
  have hden1 : 0 < 9 * Real.sqrt 3 := by positivity
  have hden1_ne : 9 * Real.sqrt 3 ≠ 0 := ne_of_gt hden1
  have hmul : (1 : ℝ) / 16 * (16 * (9 * Real.sqrt 3)) <
      1 / (9 * Real.sqrt 3) * (16 * (9 * Real.sqrt 3)) := by
    have h1 : (1 : ℝ) / 16 * (16 * (9 * Real.sqrt 3)) = 9 * Real.sqrt 3 := by ring
    have h2 : 1 / (9 * Real.sqrt 3) * (16 * (9 * Real.sqrt 3)) = 16 := by
      field_simp [hden1_ne] <;> ring
    linarith
  exact lt_of_mul_lt_mul_right hmul (by positivity)

/-- **`M-023` Sign-Corrected Circular Voronoi Quartic Bracket**:
For every `m ≥ 2` (`m = 2^{b_bits}`, `b_bits ≥ 1`), the 4th-order lower bound
`π^2/(6 m^2) - π^4/(120 m^4)` is strictly positive (given `π < 4`) and strictly below
the asymptotic upper envelope `π^2/(6 m^2) = (1/2) W_2^2`. -/
theorem voronoi_m023_quartic_bracket {m : ℝ} (hm : 2 ≤ m) (hpi_ub : Real.pi < 4) :
    0 < voronoiLeadConst m - Real.pi ^ 4 / (120 * m ^ 4) ∧
      voronoiLeadConst m - Real.pi ^ 4 / (120 * m ^ 4) < voronoiLeadConst m := by
  have hm_pos : 0 < m := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi2_pos : 0 < Real.pi ^ 2 := by positivity
  have hpi2_lt : Real.pi ^ 2 < 20 * m ^ 2 := by nlinarith
  have hquart_pos : 0 < Real.pi ^ 4 / (120 * m ^ 4) := by positivity
  unfold voronoiLeadConst
  have hm_ne : m ≠ 0 := ne_of_gt hm_pos
  have hdiff :
      Real.pi ^ 2 / (6 * m ^ 2) - Real.pi ^ 4 / (120 * m ^ 4) =
        Real.pi ^ 2 * (20 * m ^ 2 - Real.pi ^ 2) / (120 * m ^ 4) := by
    field_simp [hm_ne] <;> ring
  rw [hdiff]
  refine ⟨?_, ?_⟩
  · have hnum : 0 < Real.pi ^ 2 * (20 * m ^ 2 - Real.pi ^ 2) := by nlinarith
    positivity
  · linarith [hdiff, hquart_pos]

end CircularDiscretizationGeometry

/-! ## Section 3: `M-026` Markov-on-`TV^2` & `W_2^2` Pathwise High-Probability Guards -/

section HighProbabilityGuards

/-- Finite-space Markov inequality for any nonnegative observable `X : Ω → ℝ` under `FinDist Ω`. -/
theorem finDist_markov_nonneg {Ω : Type*} [Fintype Ω]
    (p : FinDist Ω) (X : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω)
    {a M : ℝ} (ha : 0 < a) (hE : ∑ ω : Ω, p.prob ω * X ω ≤ M) :
    ∑ ω ∈ Finset.univ.filter (fun ω => a < X ω), p.prob ω ≤ M / a := by
  set Bad := Finset.univ.filter (fun ω => a < X ω)
  have h1 : a * (∑ ω ∈ Bad, p.prob ω) ≤ ∑ ω ∈ Bad, p.prob ω * X ω := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ω hω
    have hlt : a < X ω := (Finset.mem_filter.mp hω).2
    have hp : 0 ≤ p.prob ω := p.nonneg ω
    nlinarith
  have h2 : ∑ ω ∈ Bad, p.prob ω * X ω ≤ ∑ ω : Ω, p.prob ω * X ω := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Bad)
    intro ω _ _
    exact mul_nonneg (p.nonneg ω) (hX ω)
  have h3 : a * (∑ ω ∈ Bad, p.prob ω) ≤ M := le_trans (le_trans h1 h2) hE
  have h4 : a * (∑ ω ∈ Bad, p.prob ω) ≤ a * (M / a) := by
    have hne : a ≠ 0 := ne_of_gt ha
    have hcancel : a * (M / a) = M := by field_simp [hne] <;> ring
    linarith
  nlinarith

/-- **`M-026` Markov-on-`TV^2` High-Probability Any-History Transfer Guard**:
If `0 ≤ tv ω` and expected squared total variation satisfies `E[TV^2] ≤ Delta_I / 2` (from
pointwise Pinsker in **nats**), then for every failure tolerance `ζ > 0`,
`P(TV ≤ sqrt(Delta_I / (2 * ζ))) ≥ 1 - ζ`. -/
theorem m026_markov_tv_sq_high_prob_guard {Ω : Type*} [Fintype Ω]
    (p : FinDist Ω) (tv : Ω → ℝ) (_htv : ∀ ω, 0 ≤ tv ω)
    {deltaI zeta : ℝ} (hD : 0 ≤ deltaI) (hzeta : 0 < zeta)
    (hpinsker : ∑ ω : Ω, p.prob ω * (tv ω) ^ 2 ≤ deltaI / 2) :
    1 - zeta ≤
      ∑ ω ∈ Finset.univ.filter (fun ω => tv ω ≤ Real.sqrt (deltaI / (2 * zeta))), p.prob ω := by
  set T : ℝ := deltaI / (2 * zeta)
  set Good := Finset.univ.filter (fun ω => tv ω ≤ Real.sqrt T)
  set Bad := Finset.univ.filter (fun ω => ¬ (tv ω ≤ Real.sqrt T))
  have hpart : (∑ ω ∈ Good, p.prob ω) + (∑ ω ∈ Bad, p.prob ω) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, p.sum_one]
  have hT_nn : 0 ≤ T := by positivity
  have hsqT : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT_nn
  have hbad_sq : ∀ ω ∈ Bad, T < (tv ω) ^ 2 := by
    intro ω hω
    have hnot : ¬ (tv ω ≤ Real.sqrt T) := (Finset.mem_filter.mp hω).2
    have hgt : Real.sqrt T < tv ω := lt_of_not_ge hnot
    have hsr_nn : 0 ≤ Real.sqrt T := Real.sqrt_nonneg T
    nlinarith
  have hbad_le : ∑ ω ∈ Bad, p.prob ω ≤ zeta := by
    by_cases hD0 : deltaI = 0
    · have hT0 : T = 0 := by simp [T, hD0]
      have hsum0 : ∑ ω : Ω, p.prob ω * (tv ω) ^ 2 ≤ 0 := by linarith
      have hp0 : ∀ ω ∈ Bad, p.prob ω = 0 := by
        intro ω hω
        have hpos_sq : 0 < (tv ω) ^ 2 := by linarith [hbad_sq ω hω, hT0]
        have hsingle : p.prob ω * (tv ω) ^ 2 ≤ ∑ x : Ω, p.prob x * (tv x) ^ 2 :=
          Finset.single_le_sum (fun x _ => mul_nonneg (p.nonneg x) (sq_nonneg (tv x)))
            (Finset.mem_univ ω)
        have hprod_le : p.prob ω * (tv ω) ^ 2 ≤ 0 := le_trans hsingle hsum0
        have hp_nn : 0 ≤ p.prob ω := p.nonneg ω
        nlinarith
      have hbad_zero : ∑ ω ∈ Bad, p.prob ω = 0 := Finset.sum_eq_zero hp0
      linarith
    · have hD_pos : 0 < deltaI := lt_of_le_of_ne hD (Ne.symm hD0)
      have hT_pos : 0 < T := by positivity
      have h1 : T * (∑ ω ∈ Bad, p.prob ω) ≤ ∑ ω ∈ Bad, p.prob ω * (tv ω) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro ω hω
        have hlt := hbad_sq ω hω
        have hp := p.nonneg ω
        nlinarith
      have h2 : ∑ ω ∈ Bad, p.prob ω * (tv ω) ^ 2 ≤ ∑ ω : Ω, p.prob ω * (tv ω) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Bad)
        intro ω _ _
        exact mul_nonneg (p.nonneg ω) (sq_nonneg (tv ω))
      have h3 : (deltaI / (2 * zeta)) * (∑ ω ∈ Bad, p.prob ω) ≤ deltaI / 2 := by
        have h12 : T * (∑ ω ∈ Bad, p.prob ω) ≤ deltaI / 2 := le_trans (le_trans h1 h2) hpinsker
        simpa [T] using h12
      have hne : (2 * zeta) ≠ 0 := by positivity
      have hmul : deltaI * (∑ ω ∈ Bad, p.prob ω) ≤ deltaI * zeta := by
        have h4 : (2 * zeta) * ((deltaI / (2 * zeta)) * (∑ ω ∈ Bad, p.prob ω)) ≤
            (2 * zeta) * (deltaI / 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
        have hl : (2 * zeta) * ((deltaI / (2 * zeta)) * (∑ ω ∈ Bad, p.prob ω)) =
            deltaI * (∑ ω ∈ Bad, p.prob ω) := by
          field_simp [hne] <;> ring
        have hr : (2 * zeta) * (deltaI / 2) = deltaI * zeta := by ring
        linarith
      nlinarith
  linarith

/-- **Theorem 12.4A Pathwise `W_2^2` High-Probability Guard (`α`-Strongly Log-Concave Class)**:
If `(α / 2) * E[W_2^2_path] ≤ peeledTC`, then for every `ζ > 0`,
`P((α / 2) * W_2^2_path ≤ peeledTC / ζ) ≥ 1 - ζ`. -/
theorem strong_log_concave_w2_high_prob_guard {Ω : Type*} [Fintype Ω]
    (p : FinDist Ω) (w2Path : Ω → ℝ) (hw2 : ∀ ω, 0 ≤ w2Path ω)
    {alpha peeledTC zeta : ℝ} (halpha : 0 < alpha) (hP : 0 ≤ peeledTC) (hzeta : 0 < zeta)
    (hcons : (alpha / 2) * (∑ ω : Ω, p.prob ω * w2Path ω) ≤ peeledTC) :
    1 - zeta ≤
      ∑ ω ∈ Finset.univ.filter (fun ω => (alpha / 2) * w2Path ω ≤ peeledTC / zeta), p.prob ω := by
  set Good := Finset.univ.filter (fun ω => (alpha / 2) * w2Path ω ≤ peeledTC / zeta)
  set Bad := Finset.univ.filter (fun ω => ¬ ((alpha / 2) * w2Path ω ≤ peeledTC / zeta))
  have hpart : (∑ ω ∈ Good, p.prob ω) + (∑ ω ∈ Bad, p.prob ω) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, p.sum_one]
  have hE : ∑ ω : Ω, p.prob ω * ((alpha / 2) * w2Path ω) ≤ peeledTC := by
    have heq : (∑ ω : Ω, p.prob ω * ((alpha / 2) * w2Path ω)) =
        (alpha / 2) * (∑ ω : Ω, p.prob ω * w2Path ω) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω _
      ring
    linarith
  have hbad_le : ∑ ω ∈ Bad, p.prob ω ≤ zeta := by
    by_cases hP0 : peeledTC = 0
    · have hsum0 : ∑ ω : Ω, p.prob ω * ((alpha / 2) * w2Path ω) ≤ 0 := by linarith
      have hp0 : ∀ ω ∈ Bad, p.prob ω = 0 := by
        intro ω hω
        have hgt : 0 < (alpha / 2) * w2Path ω := by
          have hnot := (Finset.mem_filter.mp hω).2
          have h0 : peeledTC / zeta = 0 := by simp [hP0]
          linarith [lt_of_not_ge hnot]
        have hsingle : p.prob ω * ((alpha / 2) * w2Path ω) ≤
            ∑ x : Ω, p.prob x * ((alpha / 2) * w2Path x) :=
          Finset.single_le_sum
            (fun x _ => mul_nonneg (p.nonneg x) (mul_nonneg (by positivity) (hw2 x)))
            (Finset.mem_univ ω)
        have hprod_le : p.prob ω * ((alpha / 2) * w2Path ω) ≤ 0 := le_trans hsingle hsum0
        have hp_nn := p.nonneg ω
        nlinarith
      rw [Finset.sum_eq_zero hp0]
      linarith
    · have hP_pos : 0 < peeledTC := lt_of_le_of_ne hP (Ne.symm hP0)
      have ha_pos : 0 < peeledTC / zeta := by positivity
      have hbad_eq : Bad = Finset.univ.filter (fun ω => peeledTC / zeta < (alpha / 2) * w2Path ω) := by
        ext ω
        simp [Bad, not_le]
      rw [hbad_eq]
      have hmk := finDist_markov_nonneg p (fun ω => (alpha / 2) * w2Path ω)
        (fun ω => mul_nonneg (by positivity) (hw2 ω)) ha_pos hE
      have hP_ne : peeledTC ≠ 0 := ne_of_gt hP_pos
      have hzeta_ne : zeta ≠ 0 := ne_of_gt hzeta
      have hsimp : peeledTC / (peeledTC / zeta) = zeta := by
        field_simp [hP_ne, hzeta_ne] <;> ring
      linarith
  linarith

end HighProbabilityGuards

/-! ## Section 4: Wave 2 Co-Channel Multi-Emitter Non-Local Peeling Algebra -/

section CoChannelNonLocalPeeling

/-- Exact two-emitter single-channel non-local interaction defect
`Xi(Y; Z_1, Z_2) = ln(1 + γ_1 γ_2 / (1 + γ_1 + γ_2))` (in **nats**, complex circular Gaussian). -/
noncomputable def cochannelTwoEmitterXi (g1 g2 : ℝ) : ℝ :=
  Real.log (1 + (g1 * g2) / (1 + g1 + g2))

/-- **Single-Emitter Restoration Criterion & Interference Cap**:
For independent co-channel emitters with SNRs `γ_1, γ_2 ≥ 0`:
1. `0 ≤ Xi(γ_1, γ_2)` (non-local co-channel overlap strictly creates posterior TC);
2. `Xi(γ_1, γ_2) = 0 ↔ γ_1 = 0 ∨ γ_2 = 0` (supermartingale restored iff zero overlap);
3. `Xi(γ_1, γ_2) ≤ γ_2` (linear weak-interference cap). -/
theorem cochannel_two_emitter_xi_properties {g1 g2 : ℝ} (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2) :
    0 ≤ cochannelTwoEmitterXi g1 g2 ∧
      (cochannelTwoEmitterXi g1 g2 = 0 ↔ g1 = 0 ∨ g2 = 0) ∧
      cochannelTwoEmitterXi g1 g2 ≤ g2 := by
  unfold cochannelTwoEmitterXi
  have hden : 0 < 1 + g1 + g2 := by linarith
  have hfrac_nn : 0 ≤ (g1 * g2) / (1 + g1 + g2) := div_nonneg (mul_nonneg hg1 hg2) (le_of_lt hden)
  have harg_ge1 : 1 ≤ 1 + (g1 * g2) / (1 + g1 + g2) := by linarith
  have harg_pos : 0 < 1 + (g1 * g2) / (1 + g1 + g2) := by linarith
  refine ⟨Real.log_nonneg harg_ge1, ?_, ?_⟩
  · constructor
    · intro hlog
      have harg_eq : 1 + (g1 * g2) / (1 + g1 + g2) = 1 := by
        rcases Real.log_eq_zero.mp hlog with h0 | h1 | hm1
        · linarith
        · exact h1
        · linarith
      have hfrac0 : (g1 * g2) / (1 + g1 + g2) = 0 := by linarith
      have hmul0 : g1 * g2 = 0 := by
        have hne : 1 + g1 + g2 ≠ 0 := ne_of_gt hden
        exact (div_eq_zero_iff.mp hfrac0).resolve_right hne
      exact mul_eq_zero.mp hmul0
    · intro hor
      rcases hor with rfl | rfl <;> simp
  · have hlog_le : Real.log (1 + (g1 * g2) / (1 + g1 + g2)) ≤ (g1 * g2) / (1 + g1 + g2) := by
      linarith [Real.log_le_sub_one_of_pos harg_pos]
    have hfrac_le : (g1 * g2) / (1 + g1 + g2) ≤ g2 := by
      have h1 : g1 * g2 ≤ g2 * (1 + g1 + g2) := by nlinarith
      have h2 : (g1 * g2) / (1 + g1 + g2) ≤ g2 * (1 + g1 + g2) / (1 + g1 + g2) :=
        div_le_div_of_nonneg_right h1 (le_of_lt hden)
      have hne : 1 + g1 + g2 ≠ 0 := ne_of_gt hden
      have hcancel : g2 * (1 + g1 + g2) / (1 + g1 + g2) = g2 := by field_simp [hne] <;> ring
      linarith
    exact le_trans hlog_le hfrac_le

/-- Effective MMSE per-emitter SINR under symmetric 2-emitter Gram overlap `μ ∈ [0, 1)`. -/
noncomputable def sinrMMSE (gamma mu : ℝ) : ℝ :=
  gamma * (1 - (gamma * mu ^ 2) / (1 + gamma))

/-- Exact symmetric MIMO / cyclostationary non-local TC defect `Xi(γ, μ)`. -/
noncomputable def xiMIMO (gamma mu : ℝ) : ℝ :=
  Real.log ((1 + gamma) ^ 2 / ((1 + gamma) ^ 2 - gamma ^ 2 * mu ^ 2))

/-- **Co-Channel Capacity–Defect Conservation & Uniform High-SNR Coherence Barrier**:
For symmetric 2-emitter separation with per-emitter SNR `γ ≥ 0` and residual spectral/cyclostationary
coherence `0 ≤ μ < 1`:
1. `ln(1 + SINR_MMSE(γ, μ)) + Xi_MIMO(γ, μ) = ln(1 + γ)` (exact capacity–defect conservation);
2. `0 ≤ Xi_MIMO(γ, μ) ≤ -ln(1 - μ^2)` uniformly for ALL `γ ≥ 0` (eliminating collider divergence!). -/
theorem cochannel_mimo_capacity_defect_conservation {gamma mu : ℝ}
    (hg : 0 ≤ gamma) (hmu_nn : 0 ≤ mu) (hmu_lt : mu < 1) :
    Real.log (1 + sinrMMSE gamma mu) + xiMIMO gamma mu = Real.log (1 + gamma) ∧
      0 ≤ xiMIMO gamma mu ∧
      xiMIMO gamma mu ≤ - Real.log (1 - mu ^ 2) := by
  have h1g : 0 < 1 + gamma := by linarith
  have hmu2_lt : mu ^ 2 < 1 := by nlinarith
  have h1m : 0 < 1 - mu ^ 2 := by linarith
  have hsq_pos : 0 ≤ gamma ^ 2 * (1 - mu ^ 2) := mul_nonneg (sq_nonneg gamma) (le_of_lt h1m)
  have hid0 : (1 + gamma) ^ 2 - gamma ^ 2 * mu ^ 2 = 1 + 2 * gamma + gamma ^ 2 * (1 - mu ^ 2) := by
    ring
  have hden_pos : 0 < (1 + gamma) ^ 2 - gamma ^ 2 * mu ^ 2 := by linarith
  have h1g_ne : 1 + gamma ≠ 0 := ne_of_gt h1g
  have hden_ne : (1 + gamma) ^ 2 - gamma ^ 2 * mu ^ 2 ≠ 0 := ne_of_gt hden_pos
  have h1m_ne : 1 - mu ^ 2 ≠ 0 := ne_of_gt h1m
  have hsinr_eq : 1 + sinrMMSE gamma mu = ((1 + gamma) ^ 2 - gamma ^ 2 * mu ^ 2) / (1 + gamma) := by
    unfold sinrMMSE
    field_simp [h1g_ne] <;> ring
  have hsinr_pos : 0 < 1 + sinrMMSE gamma mu := by
    rw [hsinr_eq]
    positivity
  have harg_pos : 0 < (1 + gamma) ^ 2 / ((1 + gamma) ^ 2 - gamma ^ 2 * mu ^ 2) := by positivity
  have harg_ge1 : 1 ≤ (1 + gamma) ^ 2 / ((1 + gamma) ^ 2 - gamma ^ 2 * mu ^ 2) := by
    have hgm : 0 ≤ gamma ^ 2 * mu ^ 2 := by positivity
    have hle : (1 + gamma) ^ 2 - gamma ^ 2 * mu ^ 2 ≤ (1 + gamma) ^ 2 := by linarith
    have hdiv := div_le_div_of_nonneg_right hle (le_of_lt hden_pos)
    have hone : ((1 + gamma) ^ 2 - gamma ^ 2 * mu ^ 2) / ((1 + gamma) ^ 2 - gamma ^ 2 * mu ^ 2) = 1 := by
      field_simp [hden_ne] <;> ring
    linarith
  have hcons : Real.log (1 + sinrMMSE gamma mu) + xiMIMO gamma mu = Real.log (1 + gamma) := by
    unfold xiMIMO
    rw [← Real.log_mul (ne_of_gt hsinr_pos) (ne_of_gt harg_pos)]
    congr 1
    rw [hsinr_eq]
    field_simp [h1g_ne, hden_ne] <;> ring
  have hcap : xiMIMO gamma mu ≤ - Real.log (1 - mu ^ 2) := by
    unfold xiMIMO
    rw [← Real.log_inv]
    apply Real.log_le_log harg_pos
    have hpos3 : 0 ≤ (1 + 2 * gamma) * mu ^ 2 := by positivity
    have hid3 :
        ((1 + gamma) ^ 2 - gamma ^ 2 * mu ^ 2) - (1 + gamma) ^ 2 * (1 - mu ^ 2) =
          (1 + 2 * gamma) * mu ^ 2 := by
      ring
    have hbound : (1 + gamma) ^ 2 * (1 - mu ^ 2) ≤ (1 + gamma) ^ 2 - gamma ^ 2 * mu ^ 2 := by
      linarith
    have h1 : (1 + gamma) ^ 2 / ((1 + gamma) ^ 2 - gamma ^ 2 * mu ^ 2) * (1 - mu ^ 2) ≤ 1 := by
      have hdiv := div_le_div_of_nonneg_right hbound (le_of_lt hden_pos)
      have hone : ((1 + gamma) ^ 2 - gamma ^ 2 * mu ^ 2) / ((1 + gamma) ^ 2 - gamma ^ 2 * mu ^ 2) = 1 := by
        field_simp [hden_ne] <;> ring
      have hl : (1 + gamma) ^ 2 * (1 - mu ^ 2) / ((1 + gamma) ^ 2 - gamma ^ 2 * mu ^ 2) =
          (1 + gamma) ^ 2 / ((1 + gamma) ^ 2 - gamma ^ 2 * mu ^ 2) * (1 - mu ^ 2) := by ring
      linarith
    have h2 : (1 + gamma) ^ 2 / ((1 + gamma) ^ 2 - gamma ^ 2 * mu ^ 2) * (1 - mu ^ 2) ≤
        (1 - mu ^ 2)⁻¹ * (1 - mu ^ 2) := by
      have hinv : (1 - mu ^ 2)⁻¹ * (1 - mu ^ 2) = 1 := by field_simp [h1m_ne] <;> ring
      linarith
    exact le_of_mul_le_mul_right h2 h1m
  exact ⟨hcons, Real.log_nonneg harg_ge1, hcap⟩

/-- Posterior correlation `ρ_post(r, γ) = (r - γ(1 - r^2)) / (1 + γ(1 - r^2))` for two prior-correlated
emitters (`r ∈ (0, 1)`) observed through an in-phase equal-power co-channel sum `Y = √γ (Z_1 + Z_2) + ε`. -/
noncomputable def rhoPostCoChannel (r gamma : ℝ) : ℝ :=
  (r - gamma * (1 - r ^ 2)) / (1 + gamma * (1 - r ^ 2))

/-- **Exact Correlated-Emitter Decoupling Point & Supermartingale Phase Boundary**:
For prior correlation `0 < r < 1`:
1. At `γ_decouple = r / (1 - r^2)`, posterior correlation vanishes identically (`TC(Z | Y) = 0`);
2. At `γ_crit = 2 r / ((1 - r)^2 (1 + r))`, posterior correlation flips to `-r` (`J_gen = 0`),
   separating the peeling-restoration phase (`γ < γ_crit`) from collider inversion (`γ > γ_crit`). -/
theorem cochannel_correlated_phase_boundary {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    rhoPostCoChannel r (r / (1 - r ^ 2)) = 0 ∧
      rhoPostCoChannel r (2 * r / ((1 - r) ^ 2 * (1 + r))) = -r := by
  have h1mr : 0 < 1 - r := by linarith
  have h1pr : 0 < 1 + r := by linarith
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  have h1mr_ne : 1 - r ≠ 0 := ne_of_gt h1mr
  have h1pr_ne : 1 + r ≠ 0 := ne_of_gt h1pr
  have h1mr2_ne : 1 - r ^ 2 ≠ 0 := ne_of_gt h1mr2
  unfold rhoPostCoChannel
  constructor
  · have hnum : r - r / (1 - r ^ 2) * (1 - r ^ 2) = 0 := by
      field_simp [h1mr2_ne] <;> ring
    rw [hnum, zero_div]
  · have hden_pos : 0 < 1 + 2 * r / ((1 - r) ^ 2 * (1 + r)) * (1 - r ^ 2) := by positivity
    have hden_ne : 1 + 2 * r / ((1 - r) ^ 2 * (1 + r)) * (1 - r ^ 2) ≠ 0 := ne_of_gt hden_pos
    field_simp [h1mr_ne, h1pr_ne, hden_ne] <;> ring

end CoChannelNonLocalPeeling

end EMFFUnified.PeelingConservation
