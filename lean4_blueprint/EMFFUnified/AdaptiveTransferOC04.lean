/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import EMFFUnified.MasterObject
public import EMFFUnified.AxiomSlotTheoryB
public import EMFFUnified.PeelingConservation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# OC04 Adaptive Archive-to-Information & Decision-Value Transfer (`EMFFUnified/AdaptiveTransferOC04.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib v4.36.0 formalization aligned 1:1 with GUT-08
(`modules/GUT_08_oc04_adaptive_transfer_bridge.md`,
`modules/GUT_08_W2_qary_m004_barrier_and_lean.md`,
`board/lemmas/L08_oc04_transfer.md`, `certificates/check_gut08_oc04_transfer.py`, and
`certificates/check_gut08_w2_qary_m004.py`):

1. **Exact Log-Loss, Dual TC-MI Coupling & Single-Tree Path-KL Conservation (`OC04-T1`)**:
   - Log-loss risk gap and bit-to-nat archive capacity floor (`bBits * Real.log 2`, `M-024`);
   - Exact Law III <-> Law IV coupling identity `TC(Z|S) - δ₀(S) = ∑ᵢ I(Θ; Zᵢ | S) - I(Θ; Z | S)`;
   - Exact per-coordinate vs. joint log-loss peeling conservation via
     `EMFFUnified.PeelingConservation.peeling_telescope_deterministic`;
   - Exact single-tree adaptive path-KL conservation `δ₀(S) = ∑_{t<L} stepKL t + unreadKL`
     (strictly scoped to a single non-repeating query tree, respecting Capsule 3 No-Go / `M-006`).
2. **Multi-Class Brier-to-KL Sharp Transfer Kernel (`OC04-T2`)**:
   - Pure finite-sum orthant decomposition proving `∑ᵢ (v i)² ≤ (1/2) (∑ᵢ |v i|)²` for every
     zero-sum vector `v` (`∑ᵢ v i = 0`), yielding the unimprovable Brier constant `C_Br = 1`
     from Pinsker's inequality (`nats`).
3. **Sharp Hard-Margin Linear 0-1 Bit-Error Transfer (`OC04-T4`)**:
   - Exact Bernoulli KL flip identity `klBer p q - (2p - 1) logOdds q = klBer p (1 - q)`;
   - Gibbs nonnegativity `0 ≤ klBer p q` proved elementarily from `Real.add_one_le_exp`;
   - Sharp pointwise inequality `max 0 (2p - 1) ≤ (1 / logOdds q) * klBer p q` (`q ∈ (0, 1/2)`)
     with **exact equality attainment at `p* = 1 - q`**, plus endpoint `p = 1`.
4. **Exact Rational Witness W2 (`BEC(2/5)` vs. `BSC(9/50)`) & Wave 2 `q`-ary M-004 Barriers
   (`OC04-T5`, `OC04-W2`)**:
   - Zero-float machine-checked proof that `I(BSC(9/50)) < I(BEC(2/5))` yet
     `R_bit(BSC(9/50)) = 9/50 < 1/5 = R_bit(BEC(2/5))` at `K = 2`, with full risk `9/125`;
   - Exact `q`-ary Kovalevskij vertex identity
     `fanoEnt q (1 - 1/k) - ln k = (1 - 1/k) ln((q - 1)/(k - 1))`;
   - Exact closed-form M-004 barriers for `q = 2` (`ln(5/4)`), `q = 3` (`ln(3/2)`),
     `q = 4` (`ln(7/4)`), and `q = 7` (`(1/2) ln 6`);
   - Machine-checked `q = 7` (`Qwen3.5-4B-EM` 7-superfamily) M-004 inversion witness
     `LEC_2` vs. `QSC(99/200)` (`I(QSC) < I(LEC_2)` yet `99/200 < 1/2`).
5. **Coupled `AxiomSlotTheoryB` Transfer (`OC04-T6`)**:
   - Unconditional Theory B-1780 archive-conditioned greedy transfer (`conditional_on_theory_b: false`);
   - Coupled `AxiomSlotTheoryB` transfer via `theoryB_d3_xt2_deficit_transfer`
     (`conditional_on_theory_b: true` on the critical branch).

All logarithms are strictly in **nats** (`Real.log`); archive bit budgets enter exclusively via
`bBits * Real.log 2`. Zero `sorry`, zero `admit`, zero `native_decide`, zero `opaque`, and zero
custom axioms.
-/

@[expose] public section

namespace EMFFUnified.AdaptiveTransferOC04

open scoped BigOperators
open EMFFUnified.MasterObject
open EMFFUnified.TheoryB
open EMFFUnified.PeelingConservation

/-! ## Section 1: Exact Log-Loss, Dual TC-MI Coupling & Single-Tree Path-KL (`OC04-T1`) -/

section LogLossAndPathKL

/-- Accounting record for a Markov-archive adaptive log-loss system (`OC04-T1`) over `n`
observable coordinates with archive capacity `bBits` (`bits`, converted to `nats` via
`bBits * Real.log 2`). All entropy, MI, TC, and KL fields are in **nats**. -/
structure ArchiveLogLossAccount (n : ℕ) where
  /-- Archive capacity in **bits**. -/
  bBits : ℝ
  /-- Full-source mutual information `I(Θ; Z)` (nats). -/
  iFull : ℝ
  /-- Archive mutual information `I(Θ; S)` (nats). -/
  iArchive : ℝ
  /-- Adaptive transcript mutual-information gain `I(Θ; H^π | S)` (nats). -/
  iAdapt : ℝ
  /-- Residual conditional mutual information `Δ_I(E, π) = I(Θ; Z | S, H^π)` (nats). -/
  deltaI : ℝ
  /-- Nonnegativity of bit budget. -/
  hbBits_nn : 0 ≤ bBits
  /-- Capacity ceiling `I(Θ; S) ≤ b_bits * ln 2` (nats, `M-024`). -/
  hiArchive_le : iArchive ≤ bBits * Real.log 2
  /-- Nonnegativity of residual conditional MI. -/
  hdeltaI_nn : 0 ≤ deltaI
  /-- Exact chain-rule identity `Δ_I = I(Θ; Z) - I(Θ; S) - I(Θ; H^π | S)` under
  Markov archive zero-leakage `I(Θ; H^π | Z, S) = 0`. -/
  hchain : deltaI = iFull - iArchive - iAdapt

/-- **Theorem `OC04-T1a` (`oc04_t1_logloss_gap_and_capacity_floor`)**:
Under Markov archive zero-leakage, the log-loss Bayes risk gap `Δ_I(E, π)` satisfies both
the exact information-flow identity and the archive bit-capacity lower bound (in **nats**),
respecting mandatory `bBits * Real.log 2` conversion (`M-024`). -/
theorem oc04_t1_logloss_gap_and_capacity_floor {n : ℕ} (acc : ArchiveLogLossAccount n)
    (oOpt : ℝ) (hoOpt : acc.iAdapt ≤ oOpt) :
    acc.deltaI = acc.iFull - acc.iArchive - acc.iAdapt ∧
    max 0 (acc.iFull - acc.bBits * Real.log 2 - oOpt) ≤ acc.deltaI := by
  refine ⟨acc.hchain, max_le acc.hdeltaI_nn ?_⟩
  linarith [acc.hchain, acc.hiArchive_le, hoOpt]

/-- **Theorem `OC04-T1b` (`oc04_t1_dual_tc_mi_coupling`)**:
Exact Law III <-> Law IV total-correlation coupling identity over `n` observable coordinates:
if `hMarg i = H(Zᵢ | S)`, `hMargTheta i = H(Zᵢ | Θ, S)`, `hJoint = H(Z | S)`, and
`hJointTheta = H(Z | Θ, S)`, then
`TC(Z | S) - TC(Z | Θ, S) = ∑ᵢ I(Θ; Zᵢ | S) - I(Θ; Z | S)`. -/
theorem oc04_t1_dual_tc_mi_coupling {n : ℕ}
    (hMarg hMargTheta : Fin n → ℝ) (hJoint hJointTheta : ℝ) :
    ((∑ i : Fin n, hMarg i) - hJoint) - ((∑ i : Fin n, hMargTheta i) - hJointTheta) =
      (∑ i : Fin n, (hMarg i - hMargTheta i)) - (hJoint - hJointTheta) := by
  rw [Finset.sum_sub_distrib]
  ring

/-- **Theorem `OC04-T1c` (`oc04_t1_coord_vs_joint_logloss_peeling`)**:
Exact per-coordinate vs. joint log-loss peeling conservation: along any step-by-step adaptive
peeling trajectory obeying `tc t = peel t + tc (t + 1)` with terminal coordinate-entropy sum
`∑ᵢ hCoordTerm i` and joint entropy `hJointTerm`, the excess coordinate-wise log-loss over
joint log-loss equals the unpeeled conditional-TC residual `tc 0 - ∑_{t < L} peel t`. -/
theorem oc04_t1_coord_vs_joint_logloss_peeling {n : ℕ}
    (hCoordTerm : Fin n → ℝ) (hJointTerm : ℝ)
    (tc peel : ℕ → ℝ) (L : ℕ)
    (hstep : ∀ t : ℕ, tc t = peel t + tc (t + 1))
    (htc_term : tc L = (∑ i : Fin n, hCoordTerm i) - hJointTerm)
    (htc_nn : 0 ≤ tc L) :
    (∑ i : Fin n, hCoordTerm i) - hJointTerm = tc 0 - ∑ t ∈ Finset.range L, peel t ∧
    0 ≤ (∑ i : Fin n, hCoordTerm i) - hJointTerm := by
  have htel := peeling_telescope_deterministic tc peel hstep L
  exact ⟨by linarith, by linarith⟩

/-- **Theorem `OC04-T1d` (`oc04_t1_single_tree_path_kl_conservation`)**:
Along any **single** causal adaptive query tree of depth `L` querying each coordinate at most
once per path (respecting Capsule 3 No-Go / `M-006`), if step-wise conditional KL against the
product reference satisfies `remKL t = stepKL t + remKL (t + 1)` with terminal unread product
KL `remKL L ≥ cTheta ≥ 0`, then:
1. `remKL 0 = (∑_{t < L} stepKL t) + remKL L` (exact single-tree path-KL conservation);
2. `(∑_{t < L} stepKL t) + cTheta ≤ remKL 0`;
3. `∑_{t < L} stepKL t ≤ remKL 0`. -/
theorem oc04_t1_single_tree_path_kl_conservation
    (remKL stepKL : ℕ → ℝ) (L : ℕ) (cTheta : ℝ)
    (hstep : ∀ t : ℕ, remKL t = stepKL t + remKL (t + 1))
    (hremL : cTheta ≤ remKL L) (hcTheta : 0 ≤ cTheta) :
    remKL 0 = (∑ t ∈ Finset.range L, stepKL t) + remKL L ∧
    (∑ t ∈ Finset.range L, stepKL t) + cTheta ≤ remKL 0 ∧
    (∑ t ∈ Finset.range L, stepKL t) ≤ remKL 0 := by
  have htel := peeling_telescope_deterministic remKL stepKL hstep L
  exact ⟨htel, by linarith, by linarith⟩

end LogLossAndPathKL

/-! ## Section 2: Sharp Multi-Class Brier-to-KL Transfer Kernel (`OC04-T2`) -/

section BrierSharpKernel

/-- Elementary finite-sum inequality (`sum_sq_le_sq_sum_nonneg`): for any nonnegative real
function on a `Finset`, the sum of squares is bounded above by the square of the sum. -/
theorem sum_sq_le_sq_sum_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht_nn : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg ht_nn
    have hih := ih ht_nn
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    nlinarith [mul_nonneg ha_nn hsum_nn]

/-- **Theorem `OC04-T2a` (`oc04_t2_brier_l2_le_half_l1_sq`)**:
Orthant-splitting sharp norm bound for zero-sum probability differences `v = p - q`:
whenever `∑ i ∈ s, v i = 0`, we have `∑ i ∈ s, (v i)² ≤ (1 / 2) * (∑ i ∈ s, |v i|)²`. -/
theorem oc04_t2_brier_l2_le_half_l1_sq {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (v : ι → ℝ) (hzero : ∑ i ∈ s, v i = 0) :
    ∑ i ∈ s, (v i) ^ 2 ≤ (1 / 2 : ℝ) * (∑ i ∈ s, |v i|) ^ 2 := by
  let vp : ι → ℝ := fun i => max (v i) 0
  let vn : ι → ℝ := fun i => max (-v i) 0
  have hvp_nn : ∀ i ∈ s, 0 ≤ vp i := fun i _ => le_max_right (v i) 0
  have hvn_nn : ∀ i ∈ s, 0 ≤ vn i := fun i _ => le_max_right (-v i) 0
  have hdiff : ∀ i : ι, v i = vp i - vn i := by
    intro i
    dsimp [vp, vn]
    rcases le_total (v i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -v i)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith : -v i ≤ 0)]; ring
  have habs : ∀ i : ι, |v i| = vp i + vn i := by
    intro i
    dsimp [vp, vn]
    rcases le_total (v i) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith : 0 ≤ -v i)]; ring
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith : -v i ≤ 0)]; ring
  have hsq : ∀ i : ι, (v i) ^ 2 = (vp i) ^ 2 + (vn i) ^ 2 := by
    intro i
    dsimp [vp, vn]
    rcases le_total (v i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -v i)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith : -v i ≤ 0)]; ring
  have hsum_eq : ∑ i ∈ s, vp i = ∑ i ∈ s, vn i := by
    have hsub : (∑ i ∈ s, vp i) - (∑ i ∈ s, vn i) = 0 := by
      rw [← Finset.sum_sub_distrib]
      simpa [hdiff] using hzero
    linarith
  have hsum_abs : ∑ i ∈ s, |v i| = 2 * ∑ i ∈ s, vp i := by
    calc
      ∑ i ∈ s, |v i| = ∑ i ∈ s, (vp i + vn i) := Finset.sum_congr rfl (fun i _ => habs i)
      _ = (∑ i ∈ s, vp i) + (∑ i ∈ s, vn i) := Finset.sum_add_distrib
      _ = 2 * ∑ i ∈ s, vp i := by linarith
  have hsq_sum : ∑ i ∈ s, (v i) ^ 2 = (∑ i ∈ s, (vp i) ^ 2) + (∑ i ∈ s, (vn i) ^ 2) := by
    calc
      ∑ i ∈ s, (v i) ^ 2 = ∑ i ∈ s, ((vp i) ^ 2 + (vn i) ^ 2) :=
        Finset.sum_congr rfl (fun i _ => hsq i)
      _ = (∑ i ∈ s, (vp i) ^ 2) + (∑ i ∈ s, (vn i) ^ 2) := Finset.sum_add_distrib
  have h1 := sum_sq_le_sq_sum_nonneg s vp hvp_nn
  have h2 := sum_sq_le_sq_sum_nonneg s vn hvn_nn
  have halg :
      (∑ i ∈ s, vp i) ^ 2 + (∑ i ∈ s, vn i) ^ 2 = (1 / 2 : ℝ) * (∑ i ∈ s, |v i|) ^ 2 := by
    rw [hsum_abs, ← hsum_eq]
    ring
  linarith

/-- **Theorem `OC04-T2b` (`oc04_t2_brier_le_kl_from_pinsker`)**:
Combining the sharp orthant-splitting bound with Pinsker's inequality (`(1/2) ‖p - q‖₁² ≤ D_KL`)
gives the unimprovable multi-class Brier-to-KL transfer constant `C_Br = 1` (in **nats**). -/
theorem oc04_t2_brier_le_kl_from_pinsker {α : Type*} [Fintype α] [DecidableEq α]
    (p q : FinDist α) (dKL : ℝ)
    (hpinsker : (1 / 2 : ℝ) * (∑ x : α, |p.prob x - q.prob x|) ^ 2 ≤ dKL) :
    ∑ x : α, (p.prob x - q.prob x) ^ 2 ≤ dKL := by
  have hzero : ∑ x : α, (p.prob x - q.prob x) = 0 := by
    rw [Finset.sum_sub_distrib, p.sum_one, q.sum_one, sub_self]
  have hbrier := oc04_t2_brier_l2_le_half_l1_sq Finset.univ (fun x => p.prob x - q.prob x) hzero
  exact le_trans hbrier hpinsker

end BrierSharpKernel

/-! ## Section 3: Sharp Hard-Margin Linear 0-1 Transfer Inequality (`OC04-T4`) -/

section HardMarginLinearTransfer

/-- Binary Kullback–Leibler divergence `D_KL(Ber(p) ‖ Ber(q))` in **nats** for `p, q ∈ (0, 1)`. -/
noncomputable def klBer (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

/-- Binary log-odds magnitude `h'(q) = ln((1 - q) / q)` in **nats** for `q ∈ (0, 1/2)`. -/
noncomputable def logOdds (q : ℝ) : ℝ :=
  Real.log ((1 - q) / q)

/-- Elementary tangent inequality (`log_le_sub_one`): `ln x ≤ x - 1` for `x > 0`, derived
directly from `Real.add_one_le_exp` and `Real.exp_log`. -/
theorem log_le_sub_one {x : ℝ} (hx : 0 < x) : Real.log x ≤ x - 1 := by
  have h := Real.add_one_le_exp (Real.log x)
  rw [Real.exp_log hx] at h
  linarith

/-- **Gibbs Nonnegativity (`klBer_nonneg`)**: `0 ≤ D_KL(Ber(p) ‖ Ber(q))` for `p, q ∈ (0, 1)`. -/
theorem klBer_nonneg {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ klBer p q := by
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hlog1 : Real.log (q / p) ≤ q / p - 1 := log_le_sub_one (div_pos hq0 hp0)
  have hlog2 : Real.log ((1 - q) / (1 - p)) ≤ (1 - q) / (1 - p) - 1 :=
    log_le_sub_one (div_pos h1q h1p)
  have hm1 : p * Real.log (q / p) ≤ p * (q / p - 1) :=
    mul_le_mul_of_nonneg_left hlog1 hp0.le
  have hm2 : (1 - p) * Real.log ((1 - q) / (1 - p)) ≤ (1 - p) * ((1 - q) / (1 - p) - 1) :=
    mul_le_mul_of_nonneg_left hlog2 h1p.le
  have hcancel1 : p * (q / p - 1) = q - p := by
    rw [mul_sub, mul_div_cancel₀ q hp0.ne', mul_one]
  have hcancel2 : (1 - p) * ((1 - q) / (1 - p) - 1) = p - q := by
    rw [mul_sub, mul_div_cancel₀ (1 - q) h1p.ne', mul_one]
    ring
  have hflip1 : Real.log (p / q) = -Real.log (q / p) := by
    rw [Real.log_div hp0.ne' hq0.ne', Real.log_div hq0.ne' hp0.ne']
    ring
  have hflip2 : Real.log ((1 - p) / (1 - q)) = -Real.log ((1 - q) / (1 - p)) := by
    rw [Real.log_div h1p.ne' h1q.ne', Real.log_div h1q.ne' h1p.ne']
    ring
  unfold klBer
  rw [hflip1, hflip2]
  linarith

/-- **Exact Bernoulli KL Flip Identity (`oc04_t4_klBer_flip_identity`)**:
For all `p, q ∈ (0, 1)`,
`D_KL(Ber(p) ‖ Ber(q)) - (2p - 1) ln((1 - q) / q) = D_KL(Ber(p) ‖ Ber(1 - q))`.
This algebraic identity gives an elementary, zero-calculus proof of Theorem `OC04-T4` and
simultaneously characterizes exact equality at `p* = 1 - q`. -/
theorem oc04_t4_klBer_flip_identity {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    klBer p q - (2 * p - 1) * logOdds q = klBer p (1 - q) := by
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  have h11q : (1 : ℝ) - (1 - q) = q := by ring
  unfold klBer logOdds
  rw [h11q,
    Real.log_div hp0.ne' hq0.ne',
    Real.log_div h1p.ne' h1q.ne',
    Real.log_div h1q.ne' hq0.ne',
    Real.log_div hp0.ne' h1q.ne',
    Real.log_div h1p.ne' hq0.ne']
  ring

/-- **Theorem `OC04-T4a` (`oc04_t4_margin_linear_pointwise_sharp`)**:
For every degraded posterior `q ∈ (0, 1/2)` with log-odds `λ = logOdds q = ln((1 - q)/q) > 0`
and every `p ∈ (0, 1)`:
1. `0 < logOdds q`;
2. `max 0 (2p - 1) ≤ (1 / logOdds q) * D_KL(Ber(p) ‖ Ber(q))` (sharp linear margin bound);
3. **Exact equality attainment** at the symmetric flip posterior `p* = 1 - q`. -/
theorem oc04_t4_margin_linear_pointwise_sharp {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hqhalf : q < 1 / 2) :
    0 < logOdds q ∧
    max 0 (2 * p - 1) ≤ (1 / logOdds q) * klBer p q ∧
    max 0 (2 * (1 - q) - 1) = (1 / logOdds q) * klBer (1 - q) q := by
  have hq1 : q < 1 := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hgt1 : 1 < (1 - q) / q := by
    rw [one_lt_div hq0]
    linarith
  have hlam_pos : 0 < logOdds q := Real.log_pos hgt1
  have hkl_nn : 0 ≤ klBer p q := klBer_nonneg hp0 hp1 hq0 hq1
  have hflip_nn : 0 ≤ klBer p (1 - q) := klBer_nonneg hp0 hp1 h1q (by linarith)
  have hid := oc04_t4_klBer_flip_identity hp0 hp1 hq0 hq1
  have hbound : max 0 (2 * p - 1) ≤ (1 / logOdds q) * klBer p q := by
    have hrew : (1 / logOdds q) * klBer p q = klBer p q / logOdds q := by ring
    refine max_le ?_ ?_
    · exact mul_nonneg (one_div_nonneg.mpr hlam_pos.le) hkl_nn
    · rw [hrew, le_div_iff₀ hlam_pos]
      linarith
  have heq : max 0 (2 * (1 - q) - 1) = (1 / logOdds q) * klBer (1 - q) q := by
    have hpos_rhs : 0 ≤ 2 * (1 - q) - 1 := by linarith
    have hid_star := oc04_t4_klBer_flip_identity h1q (by linarith : 1 - q < 1) hq0 hq1
    have h11q_pos : (0 : ℝ) < 1 - (1 - q) := by linarith
    have hkl_zero : klBer (1 - q) (1 - q) = 0 := by
      unfold klBer
      rw [div_self h1q.ne', div_self h11q_pos.ne', Real.log_one]
      ring
    have hkl_eq : klBer (1 - q) q = (2 * (1 - q) - 1) * logOdds q := by linarith
    have hcancel : (1 / logOdds q) * ((2 * (1 - q) - 1) * logOdds q) = 2 * (1 - q) - 1 := by
      calc
        (1 / logOdds q) * ((2 * (1 - q) - 1) * logOdds q)
            = (2 * (1 - q) - 1) * (logOdds q / logOdds q) := by ring
        _ = (2 * (1 - q) - 1) * 1 := by rw [div_self hlam_pos.ne']
        _ = 2 * (1 - q) - 1 := by ring
    rw [max_eq_right hpos_rhs, hkl_eq, hcancel]
  exact ⟨hlam_pos, hbound, heq⟩

/-- **Theorem `OC04-T4b` (`oc04_t4_margin_linear_endpoint_one`)**:
Complementing `OC04-T4a` at the deterministic boundary `p = 1` (where `D_KL(Ber(1) ‖ Ber(q))
= -ln q`): `1 < (1 / logOdds q) * (-Real.log q)` for every `q ∈ (0, 1/2)`. -/
theorem oc04_t4_margin_linear_endpoint_one {q : ℝ} (hq0 : 0 < q) (hqhalf : q < 1 / 2) :
    1 < (1 / logOdds q) * (-Real.log q) := by
  have h1q : 0 < 1 - q := by linarith
  have h1q_lt1 : 1 - q < 1 := by linarith
  have hgt1 : 1 < (1 - q) / q := by
    rw [one_lt_div hq0]
    linarith
  have hlam_pos : 0 < logOdds q := Real.log_pos hgt1
  have hlog1q_neg : Real.log (1 - q) < 0 := Real.log_neg h1q h1q_lt1
  have hdiff : -Real.log q - logOdds q = -Real.log (1 - q) := by
    unfold logOdds
    rw [Real.log_div h1q.ne' hq0.ne']
    ring
  have hrew : (1 / logOdds q) * (-Real.log q) = (-Real.log q) / logOdds q := by ring
  rw [hrew, lt_div_iff₀ hlam_pos]
  linarith

end HardMarginLinearTransfer

/-! ## Section 4: Exact Rational Witness W2 (`BEC(2/5)` vs `BSC(9/50)`) & `q`-ary M-004 Barriers -/

section WitnessW2AndQaryM004

/-- Binary Shannon entropy `h(p) = -(p ln p + (1 - p) ln(1 - p))` in **nats**. -/
noncomputable def binEnt (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p))

/-- Exact `q`-ary Fano upper entropy `F_q(r) = h(r) + r ln(q - 1)` in **nats**. -/
noncomputable def fanoEnt (q : ℕ) (r : ℝ) : ℝ :=
  binEnt r + r * Real.log ((q : ℝ) - 1)

/-- **Machine-Checked Exact Rational Witness W2 (`oc04_w2_bec_beats_bsc_mi_yet_loses_bit_error`)**:
At `K = 2` under one shared 1-bit Markov archive (`n_col = 5`), policy `π_A` unlocking `BEC(2/5)`
achieves mutual information `I_BEC = (3/5) ln 2` and bit error `R_BEC = 1/5`, whereas policy `π_B`
unlocking `BSC(9/50)` achieves `I_BSC = ln 2 - h(9/50)` and `R_BSC = 9/50` (full-source error
`R_full = (2/5)(9/50) = 9/125`). Proved with **zero floating-point approximation**:
1. `I_BSC < I_BEC` (strictly higher mutual information for `BEC(2/5)`);
2. `R_BSC < R_BEC` (strictly lower 0-1 Bayes bit error for `BSC(9/50)`);
3. `R_full = 9/125` (strictly below both `K = 2` policies). -/
theorem oc04_w2_bec_beats_bsc_mi_yet_loses_bit_error :
    (Real.log 2 - binEnt (9 / 50 : ℝ)) < (3 / 5 : ℝ) * Real.log 2 ∧
    (9 / 50 : ℝ) < (1 / 5 : ℝ) ∧
    (2 / 5 : ℝ) * (9 / 50 : ℝ) = (9 / 125 : ℝ) := by
  have hbit : (9 / 50 : ℝ) < (1 / 5 : ℝ) := by norm_num
  have hfull : (2 / 5 : ℝ) * (9 / 50 : ℝ) = (9 / 125 : ℝ) := by norm_num
  have h59 : (2 : ℝ) ^ 20 < (5 : ℝ) ^ 9 := by norm_num
  have h45 : (5 : ℝ) * 9 < 50 := by norm_num
  have hpow9 : (5 : ℝ) ^ 9 * (9 : ℝ) ^ 9 < (50 : ℝ) ^ 9 := by
    rw [← mul_pow]
    exact pow_lt_pow_left₀ h45 (by positivity) (by norm_num)
  have hprod1 : (2 : ℝ) ^ 20 * (9 : ℝ) ^ 9 < (50 : ℝ) ^ 9 :=
    lt_trans (mul_lt_mul_of_pos_right h59 (by positivity)) hpow9
  have hpow41 : (41 : ℝ) ^ 41 < (50 : ℝ) ^ 41 :=
    pow_lt_pow_left₀ (by norm_num : (41 : ℝ) < 50) (by positivity) (by norm_num)
  have hpow_strict : (2 : ℝ) ^ 20 * (9 : ℝ) ^ 9 * (41 : ℝ) ^ 41 < (50 : ℝ) ^ 50 := by
    have hstep1 : (2 : ℝ) ^ 20 * (9 : ℝ) ^ 9 * (41 : ℝ) ^ 41 < (50 : ℝ) ^ 9 * (41 : ℝ) ^ 41 :=
      mul_lt_mul_of_pos_right hprod1 (by positivity)
    have hstep2 : (50 : ℝ) ^ 9 * (41 : ℝ) ^ 41 < (50 : ℝ) ^ 9 * (50 : ℝ) ^ 41 :=
      mul_lt_mul_of_pos_left hpow41 (by positivity)
    have hcomb : (50 : ℝ) ^ 9 * (50 : ℝ) ^ 41 = (50 : ℝ) ^ 50 := by
      rw [← pow_add]
    exact lt_trans hstep1 (hcomb ▸ hstep2)
  have hlog_strict :
      Real.log ((2 : ℝ) ^ 20 * (9 : ℝ) ^ 9 * (41 : ℝ) ^ 41) < Real.log ((50 : ℝ) ^ 50) :=
    Real.log_lt_log (by positivity) hpow_strict
  have hlog_lhs :
      Real.log ((2 : ℝ) ^ 20 * (9 : ℝ) ^ 9 * (41 : ℝ) ^ 41) =
        20 * Real.log 2 + 9 * Real.log 9 + 41 * Real.log 41 := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    simp only [Nat.cast_ofNat]
  have hlog_rhs : Real.log ((50 : ℝ) ^ 50) = 50 * Real.log 50 := by
    rw [Real.log_pow]
    simp only [Nat.cast_ofNat]
  have h50_ineq : 20 * Real.log 2 + 9 * Real.log 9 + 41 * Real.log 41 < 50 * Real.log 50 := by
    linarith
  have h1m : (1 : ℝ) - 9 / 50 = 41 / 50 := by norm_num
  have hbin :
      binEnt (9 / 50 : ℝ) =
        -((9 / 50 : ℝ) * (Real.log 9 - Real.log 50) +
          (41 / 50 : ℝ) * (Real.log 41 - Real.log 50)) := by
    unfold binEnt
    rw [h1m, Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
  have hmi : (Real.log 2 - binEnt (9 / 50 : ℝ)) < (3 / 5 : ℝ) * Real.log 2 := by
    rw [hbin]
    linarith
  exact ⟨hmi, hbit, hfull⟩

/-- **Wave 2 `q`-ary Kovalevskij Vertex Exact Identity (`oc04_w2_qary_vertex_exact_formula`)**:
For every integer alphabet size `q ≥ k ≥ 2`, the exact vertical gap between the `q`-ary Fano
upper curve `F_q` and the Kovalevskij lower vertex `(1 - 1/k, ln k)` simplifies with exact
cancellation of `ln k` to:
`F_q(1 - 1/k) - ln k = (1 - 1/k) ln((q - 1) / (k - 1))`. -/
theorem oc04_w2_qary_vertex_exact_formula (q k : ℕ) (hk : 2 ≤ k) (hq : k ≤ q) :
    fanoEnt q (1 - 1 / (k : ℝ)) - Real.log (k : ℝ) =
      (1 - 1 / (k : ℝ)) * Real.log (((q : ℝ) - 1) / ((k : ℝ) - 1)) := by
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hq_r : (k : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hrk : (1 : ℝ) - 1 / (k : ℝ) = ((k : ℝ) - 1) / (k : ℝ) := by
    rw [sub_div, div_self hk_pos.ne']
  have h1mrk : (1 : ℝ) - (1 - 1 / (k : ℝ)) = 1 / (k : ℝ) := by ring
  have hpart : ((k : ℝ) - 1) / (k : ℝ) + 1 / (k : ℝ) = 1 := by
    rw [← add_div, sub_add_cancel, div_self hk_pos.ne']
  have hlk :
      ((k : ℝ) - 1) / (k : ℝ) * Real.log (k : ℝ) +
        (1 / (k : ℝ)) * Real.log (k : ℝ) = Real.log (k : ℝ) := by
    rw [← add_mul, hpart, one_mul]
  unfold fanoEnt binEnt
  rw [h1mrk, hrk,
    Real.log_div hkm1_pos.ne' hk_pos.ne',
    Real.log_div one_ne_zero hk_pos.ne',
    Real.log_one,
    Real.log_div hqm1_pos.ne' hkm1_pos.ne']
  calc
    -((((k : ℝ) - 1) / (k : ℝ)) * (Real.log ((k : ℝ) - 1) - Real.log (k : ℝ)) +
        1 / (k : ℝ) * (0 - Real.log (k : ℝ))) +
      ((k : ℝ) - 1) / (k : ℝ) * Real.log ((q : ℝ) - 1) - Real.log (k : ℝ)
        = ((k : ℝ) - 1) / (k : ℝ) * (Real.log ((q : ℝ) - 1) - Real.log ((k : ℝ) - 1)) +
          (((k : ℝ) - 1) / (k : ℝ) * Real.log (k : ℝ) +
            (1 / (k : ℝ)) * Real.log (k : ℝ) - Real.log (k : ℝ)) := by ring
    _ = ((k : ℝ) - 1) / (k : ℝ) * (Real.log ((q : ℝ) - 1) - Real.log ((k : ℝ) - 1)) := by
          rw [hlk, sub_self, add_zero]

/-- **Wave 2 Exact Closed-Form M-004 Barriers (`oc04_w2_exact_barriers_q2_q3_q4_q7`)**:
Exact symbolic verification (zero approximation) of the four flagship `q`-ary M-004 barriers:
- `q = 2` (`R* = 1/5`): `Δ_M004(2) = ln(5/4)`;
- `q = 3` (`R* = 1/3`): `Δ_M004(3) = ln(3/2)`;
- `q = 4` (`R* = 3/7`): `Δ_M004(4) = ln(7/4)`;
- `q = 7` (`Qwen3.5-4B-EM` 7-superfamily head, vertex `k = 2`, `R* = 1/2`):
  `Δ_M004(7) = (1/2) ln 6`. -/
theorem oc04_w2_exact_barriers_q2_q3_q4_q7 :
    (fanoEnt 2 (1 / 5 : ℝ) - (2 * Real.log 2) * (1 / 5 : ℝ) = Real.log (5 / 4 : ℝ)) ∧
    (fanoEnt 3 (1 / 3 : ℝ) - (2 * Real.log 2) * (1 / 3 : ℝ) = Real.log (3 / 2 : ℝ)) ∧
    (fanoEnt 4 (3 / 7 : ℝ) - (2 * Real.log 2) * (3 / 7 : ℝ) = Real.log (7 / 4 : ℝ)) ∧
    (fanoEnt 7 (1 / 2 : ℝ) - Real.log 2 = (1 / 2 : ℝ) * Real.log 6) := by
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    simp only [Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold fanoEnt binEnt
    have h1 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    have h2 : (1 : ℝ) - 1 / 5 = 4 / 5 := by norm_num
    rw [h1, h2, Real.log_one,
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_one, hlog4]
    ring
  · unfold fanoEnt binEnt
    have h1 : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
    have h2 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
    rw [h1, h2,
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_one]
    ring
  · unfold fanoEnt binEnt
    have h1 : ((4 : ℕ) : ℝ) - 1 = 3 := by norm_num
    have h2 : (1 : ℝ) - 3 / 7 = 4 / 7 := by norm_num
    rw [h1, h2,
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      hlog4]
    ring
  · have hv := oc04_w2_qary_vertex_exact_formula 7 2 (by norm_num) (by norm_num)
    have h2 : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    have h6 : (((7 : ℕ) : ℝ) - 1) / (((2 : ℕ) : ℝ) - 1) = 6 := by norm_num
    have hc2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2, h6, hc2] at hv
    exact hv

/-- **Wave 2 `q = 7` Superfamily M-004 Inversion Witness (`oc04_w2_q7_lec2_vs_qsc_inversion`)**:
Directly modeling the 7-superfamily head of `Qwen3.5-4B-EM`, the 2-subset confusion channel
`W₁ = LEC₂` (`I₁ = ln 7 - ln 2`, `R₁ = 1/2`) strictly beats `W₂ = QSC(99/200)`
(`I₂ = ln 7 - F₇(99/200)`, `R₂ = 99/200`) in mutual information (`I₂ < I₁`, by `> 1.279 bits`)
while suffering strictly worse 0-1 classification error (`99/200 < 1/2`). -/
theorem oc04_w2_q7_lec2_vs_qsc_inversion :
    (Real.log 7 - fanoEnt 7 (99 / 200 : ℝ)) < (Real.log 7 - Real.log 2) ∧
    (99 / 200 : ℝ) < (1 / 2 : ℝ) := by
  have hbit : (99 / 200 : ℝ) < (1 / 2 : ℝ) := by norm_num
  have h1m : (1 : ℝ) - 99 / 200 = 101 / 200 := by norm_num
  have hlog99 : Real.log (99 / 200 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hlog101 : Real.log (101 / 200 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hbin_pos : 0 < binEnt (99 / 200 : ℝ) := by
    unfold binEnt
    rw [h1m]
    nlinarith
  have h89 : ((2 : ℝ) ^ 3) ^ 34 < ((3 : ℝ) ^ 2) ^ 34 :=
    pow_lt_pow_left₀ (by norm_num : (2 : ℝ) ^ 3 < (3 : ℝ) ^ 2) (by positivity) (by norm_num)
  have h2_102 : (2 : ℝ) ^ 102 < (3 : ℝ) ^ 68 := by
    simpa [← pow_mul] using h89
  have h2_101 : (2 : ℝ) ^ 101 < (2 : ℝ) ^ 102 := by
    have hsucc : (2 : ℝ) ^ 102 = (2 : ℝ) ^ 101 * 2 := by rw [pow_succ]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ 101 := by positivity
    linarith
  have h3_68 : (3 : ℝ) ^ 68 ≤ (3 : ℝ) ^ 99 := by
    have hadd : (3 : ℝ) ^ 99 = (3 : ℝ) ^ 68 * (3 : ℝ) ^ 31 := by rw [← pow_add]
    have hge1 : (1 : ℝ) ≤ (3 : ℝ) ^ 31 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
    have hpos : (0 : ℝ) ≤ (3 : ℝ) ^ 68 := by positivity
    nlinarith
  have h2_lt_3 : (2 : ℝ) ^ 101 < (3 : ℝ) ^ 99 := lt_of_lt_of_le (lt_trans h2_101 h2_102) h3_68
  have h200_lt_699 : (2 : ℝ) ^ 200 < (6 : ℝ) ^ 99 := by
    have hlhs : (2 : ℝ) ^ 200 = (2 : ℝ) ^ 99 * (2 : ℝ) ^ 101 := by rw [← pow_add]
    have hrhs : (6 : ℝ) ^ 99 = (2 : ℝ) ^ 99 * (3 : ℝ) ^ 99 := by
      rw [← mul_pow]
      norm_num
    rw [hlhs, hrhs]
    exact mul_lt_mul_of_pos_left h2_lt_3 (by positivity)
  have hlog_ineq : Real.log ((2 : ℝ) ^ 200) < Real.log ((6 : ℝ) ^ 99) :=
    Real.log_lt_log (by positivity) h200_lt_699
  rw [Real.log_pow, Real.log_pow] at hlog_ineq
  simp only [Nat.cast_ofNat] at hlog_ineq
  have hlog_scaled : Real.log 2 < (99 / 200 : ℝ) * Real.log 6 := by linarith
  have hfano_gt : Real.log 2 < fanoEnt 7 (99 / 200 : ℝ) := by
    unfold fanoEnt
    have h7m1 : ((7 : ℕ) : ℝ) - 1 = 6 := by norm_num
    rw [h7m1]
    linarith
  exact ⟨by linarith, hbit⟩

end WitnessW2AndQaryM004

/-! ## Section 5: Coupled Archive + `AxiomSlotTheoryB` Transfer (`OC04-T6`) -/

section CoupledAxiomSlotTransfer

/-- **Theorem `OC04-T6a` (`oc04_t6_unconditional_archive_greedy_transfer`)**:
Unconditional (`conditional_on_theory_b: false`) Law III -> Law IV archive-conditioned greedy
log-loss risk transfer directly from Theory B-1780 Theorem 1 (`G_greedy ≥ (k/n)(Δ_I(E,0) - δ_0)`).
Uses no pending Theory B constants. -/
theorem oc04_t6_unconditional_archive_greedy_transfer
    (nCol kRead : ℕ) (deltaI0 delta0 gGreedy oOpt : ℝ)
    (hk_le : kRead ≤ nCol) (hn_pos : 0 < nCol)
    (hopt_ge : gGreedy ≤ oOpt)
    (hthm1 : ((kRead : ℝ) / (nCol : ℝ)) * (deltaI0 - delta0) ≤ gGreedy) :
    0 ≤ (kRead : ℝ) / (nCol : ℝ) ∧
    (kRead : ℝ) / (nCol : ℝ) ≤ 1 ∧
    deltaI0 - oOpt ≤ deltaI0 - gGreedy ∧
    deltaI0 - gGreedy ≤
      (1 - (kRead : ℝ) / (nCol : ℝ)) * deltaI0 + ((kRead : ℝ) / (nCol : ℝ)) * delta0 := by
  have hn_r : (0 : ℝ) < (nCol : ℝ) := Nat.cast_pos.mpr hn_pos
  have hk_r : (kRead : ℝ) ≤ (nCol : ℝ) := by exact_mod_cast hk_le
  have hkn_nn : 0 ≤ (kRead : ℝ) / (nCol : ℝ) := div_nonneg (Nat.cast_nonneg kRead) hn_r.le
  have hkn_le : (kRead : ℝ) / (nCol : ℝ) ≤ 1 := (div_le_one hn_r).mpr hk_r
  have halg :
      (1 - (kRead : ℝ) / (nCol : ℝ)) * deltaI0 + ((kRead : ℝ) / (nCol : ℝ)) * delta0 =
        deltaI0 - ((kRead : ℝ) / (nCol : ℝ)) * (deltaI0 - delta0) := by ring
  exact ⟨hkn_nn, hkn_le, by linarith, by linarith⟩

/-- **Theorem `OC04-T6b` (`oc04_t6_slot_coupled_greedy_transfer`)**:
Pluggable `AxiomSlotTheoryB`-parameterized OC04 greedy log-loss transfer (`OC04-T6`),
composing `ArchiveLogLossAccount` with GUT-06's `theoryB_d3_xt2_deficit_transfer` across the
unconditional (`deltaIVUncond`), subcritical linear (`deltaIVLin`), and critical (`deltaIVCrit`,
`CONDITIONAL_ON_THEORY_B`) branches. -/
theorem oc04_t6_slot_coupled_greedy_transfer
    (slot : AxiomSlotTheoryB) (deltaI0 oOpt gGreedy delta0 : ℝ)
    (hoOpt : 0 ≤ oOpt) (hδ0 : 0 ≤ delta0) :
    (((slot.kRead : ℝ) / (slot.nCol : ℝ)) * oOpt - gGreedy ≤
        slot.eAlpha ((slot.kRead : ℝ) / (slot.nCol : ℝ)) delta0 →
      deltaI0 - gGreedy ≤ (deltaI0 - oOpt) + deltaIVUncond slot oOpt delta0) ∧
    (∀ α, 0 ≤ α → α < slot.rCrit →
      α * oOpt - gGreedy ≤ slot.eAlpha α delta0 →
      deltaI0 - gGreedy ≤ (deltaI0 - oOpt) + deltaIVLin slot α oOpt delta0) ∧
    (0 < delta0 → delta0 ≤ slot.deltaCrit →
      slot.rCrit * oOpt - gGreedy ≤ slot.eAlpha slot.rCrit delta0 →
      deltaI0 - gGreedy ≤ (deltaI0 - oOpt) + deltaIVCrit slot oOpt delta0) := by
  have hd3 := theoryB_d3_xt2_deficit_transfer slot oOpt gGreedy delta0 hoOpt hδ0
  refine ⟨?_, ?_, ?_⟩
  · intro hop
    have h := hd3.1.2 hop
    linarith
  · intro α hα0 hαlt hop
    have h := (hd3.2.1 α hα0 hαlt).2 hop
    linarith
  · intro hδpos hδle hop
    have h := (hd3.2.2 hδpos hδle).2 hop
    linarith

end CoupledAxiomSlotTransfer

end EMFFUnified.AdaptiveTransferOC04
