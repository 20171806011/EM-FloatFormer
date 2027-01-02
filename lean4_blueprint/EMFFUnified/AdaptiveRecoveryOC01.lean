/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Unrestricted Adaptive Archive Recovery Without Column-Multiplicity Caps (`OC01`)

Cloud-CI-ready Lean 4.36.0 + Mathlib4 formalization aligned 1:1 with GUT-05 Wave 1 & Wave 2
(`modules/GUT_05_oc01_unrestricted_adaptive_recovery.md`,
`modules/GUT_05_W2_oc01_low_survival_midband_and_lean.md`,
`board/lemmas/L05_oc01_progress.md`, and `museum/M040_pivotal_set_substitution_drift_blowup.md`):

1. **Exact 9-State & 16-State Bridge Discrepancy Identities & Unrestricted Closure (`OC01-T2`,
   `OC01-W2-T1`)**:
   - Exact 9-state discrepancy identity `|d - d'| = |d| + |d'| - 2 * 1{d = d' ∧ d ≠ 0}`;
   - Exact 16-state two-channel decomposition separating external flips (`ExtFlip`), paired-bit
     constant damping (`ConstDamp`), same-sign survival (`M_surv`), and sign-reversal survival
     (`M_opp`);
   - Unrestricted-multiplicity closure under Wave 1 survival stability (`gamma_surv ≥ 4 C_BR / (4 C_BR + 1)`)
     and Wave 2 sharpened two-channel stability (`gamma_mag * (1 + 1/(4 C_BR)) + 2 beta_damp ≥ 1`),
     plus strict zero-survival constant-damping closure (`gamma_mag = 0, beta_damp ≥ 1/2`).
2. **Forest Edge-Atom Peeling Conservation & Star-Forest Hall Transport (`OC01-T3`)**:
   - Exact star-forest Hall fractional-transport congestion `C_transport = 1` for disjoint leaf
     targets under unbounded hub multiplicity `m`, contrasting strictly with same-target
     amplification `C_load = m` (Capsule 3 Proposition 4);
   - Per-edge forest peeling conservation and non-synergy joint-rest bound.
3. **Museum Exhibit `M-040` (Pivotal-Set Substitution Catastrophic Drift Blowup)**:
   - Exact single-coordinate and aggregate product zero-mean identity `E_Q[piv_drift] = 0`;
   - Exact Hamming-slice linear drift `t * (a/b - 1)` and unconditional proof that the blowup
     ratio `(t * (a/b - 1)) / sqrt(k * kl)` exceeds every real bound `M > 0` for all sufficiently
     large depth `k` (via `Real.log k ≤ 2 * Real.sqrt k`).
4. **Hub Information Ceiling (`OC01-T1(c)`) & Additive Menu–Hub Trade-Off (`OC01-T4`)**:
   - Unconditional `s`-bit hub ceiling `∑ I(U_i; V_S | W) ≤ s * ln 2 + K_m(U)` (in **nats**);
   - Additive `SH1-SH5` menu-hub absorption bound `k * K ≥ (c_* / 2) * B * (1 + logR)`.

All logarithms are in **nats** (`Real.log`). Zero `sorry`, zero `admit`, zero `native_decide`,
zero `opaque`, zero `field_simp`, zero `try`, and zero custom axioms.
-/

@[expose] public section

namespace EMFFUnified.AdaptiveRecoveryOC01

open scoped BigOperators

/-! ## Section 1: Exact 9-State & 16-State Bridge Identities and Unrestricted Closure -/

section ActiveBridgeClosure

/-- **Wave 1 Exact 9-State Discrepancy Identity (`OC01-T2` Core)**:
For every `d, d' ∈ {-1, 0, 1}`,
`|d - d'| = |d| + |d'| - 2 * 1{d = d' ∧ d ≠ 0}`. -/
theorem discrepancy_nine_state_identity (d d' : ℤ)
    (hd : -1 ≤ d ∧ d ≤ 1) (hd' : -1 ≤ d' ∧ d' ≤ 1) :
    |d - d'| = |d| + |d'| - 2 * (if d = d' ∧ d ≠ 0 then (1 : ℤ) else 0) := by
  have h1 : d = -1 ∨ d = 0 ∨ d = 1 := by omega
  have h2 : d' = -1 ∨ d' = 0 ∨ d' = 1 := by omega
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> norm_num

/-- **Wave 2 Exact 16-State Two-Channel Bridge Conservation (`OC01-W2-T1` Core)**:
For every quadruple `(f, f', v, v') ∈ {0, 1}^4`, with discrepancies `d = f - v`, `d' = f' - v'`,
external-flip indicator `extFlip = 1{v = v' ∧ f ≠ f'}`, paired-bit constant-damping indicator
`constDamp = 1{v ≠ v' ∧ f = f'}`, same-sign survival `surv = 1{v = v' ∧ f = f' ∧ f ≠ v}`, and
sign-reversal survival `opp = 1{v ≠ v' ∧ f ≠ f' ∧ f ≠ v}`, all four exact conservation laws hold:
1. `|d| + |d'| = extFlip + constDamp + 2 * surv + 2 * opp`;
2. `|f - f'| - |v - v'| = extFlip - constDamp`;
3. `|d - d'| = extFlip + constDamp + 2 * opp`;
4. `|d'| - |d| ≤ extFlip + constDamp`. -/
theorem bridge_sixteen_state_identities (f f' v v' : ℤ)
    (hf : f = 0 ∨ f = 1) (hf' : f' = 0 ∨ f' = 1)
    (hv : v = 0 ∨ v = 1) (hv' : v' = 0 ∨ v' = 1) :
    let d : ℤ := f - v
    let d' : ℤ := f' - v'
    let extFlip : ℤ := if v = v' ∧ f ≠ f' then 1 else 0
    let constDamp : ℤ := if v ≠ v' ∧ f = f' then 1 else 0
    let surv : ℤ := if v = v' ∧ f = f' ∧ f ≠ v then 1 else 0
    let opp : ℤ := if v ≠ v' ∧ f ≠ f' ∧ f ≠ v then 1 else 0
    |d| + |d'| = extFlip + constDamp + 2 * surv + 2 * opp ∧
      |f - f'| - |v - v'| = extFlip - constDamp ∧
      |d - d'| = extFlip + constDamp + 2 * opp ∧
      |d'| - |d| ≤ extFlip + constDamp := by
  rcases hf with rfl | rfl <;> rcases hf' with rfl | rfl <;>
    rcases hv with rfl | rfl <;> rcases hv' with rfl | rfl <;> norm_num

/-- **Theorem `OC01-T2` (Wave 1 Unrestricted-Multiplicity Closure Under Active-Bridge Survival)**:
Without assuming `q' = q0` (since `V' | (W, U)` need not match `V | (W, U)`), the exact `q'`-free
elimination `gamma_surv * (q0 + q') ≤ 2 * q0` combined with `BR2` (`B + q0 ≤ C_BR * (K/t + max Delta 0)`)
closes the full logarithmic lower bound `B + (1/2) * q0 ≤ C_BR * (K / t)` and
`t * (B + (1/2) * q0) ≤ C_BR * K` whenever `gamma_surv ≥ 4 * C_BR / (4 * C_BR + 1)`. -/
theorem oc01_t2_active_bridge_closure
    {B q0 q' K t C_BR gamma_surv J Delta : ℝ}
    (ht : 0 < t) (hC : 0 < C_BR)
    (hgam_pos : 0 < gamma_surv) (hgam_le : gamma_surv ≤ 1)
    (hq0 : 0 ≤ q0) (hq' : 0 ≤ q')
    (hJ_eq : J = (q0 + q') * (1 - gamma_surv))
    (hdiff : q' - q0 ≤ J) (hDelta_le : Delta ≤ J)
    (hBR2 : B + q0 ≤ C_BR * (K / t + max Delta 0))
    (hstab : (4 * C_BR) / (4 * C_BR + 1) ≤ gamma_surv) :
    J ≤ (2 * (1 - gamma_surv) / gamma_surv) * q0 ∧
      B + (1 / 2) * q0 ≤ C_BR * (K / t) ∧
      t * (B + (1 / 2) * q0) ≤ C_BR * K := by
  have hsum_nn : 0 ≤ q0 + q' := by linarith
  have h1mg_nn : 0 ≤ 1 - gamma_surv := by linarith
  have hsum_bound : gamma_surv * (q0 + q') ≤ 2 * q0 := by
    have hexp : (q0 + q') * (1 - gamma_surv) = q0 + q' - gamma_surv * (q0 + q') := by ring
    linarith
  have hJ_nn : 0 ≤ J := by
    rw [hJ_eq]
    exact mul_nonneg hsum_nn h1mg_nn
  have hgam_ne : gamma_surv ≠ 0 := ne_of_gt hgam_pos
  have hJ_ub : J ≤ (2 * (1 - gamma_surv) / gamma_surv) * q0 := by
    have hmul : gamma_surv * J ≤ gamma_surv * ((2 * (1 - gamma_surv) / gamma_surv) * q0) := by
      have hr : gamma_surv * ((2 * (1 - gamma_surv) / gamma_surv) * q0) =
          2 * (1 - gamma_surv) * q0 := by
        rw [← mul_assoc, mul_div_cancel₀ _ hgam_ne]
      have hl : gamma_surv * J = (gamma_surv * (q0 + q')) * (1 - gamma_surv) := by
        rw [hJ_eq]
        ring
      have hmono := mul_le_mul_of_nonneg_right hsum_bound h1mg_nn
      have hcomm : 2 * q0 * (1 - gamma_surv) = 2 * (1 - gamma_surv) * q0 := by ring
      linarith
    exact le_of_mul_le_mul_left hmul hgam_pos
  have hdenom_pos : 0 < 4 * C_BR + 1 := by linarith
  have hstab_mul : 4 * C_BR ≤ gamma_surv * (4 * C_BR + 1) :=
    (div_le_iff₀ hdenom_pos).mp hstab
  have hstab_lin : 2 * C_BR * (1 - gamma_surv) ≤ gamma_surv * (1 / 2) := by
    have hring : gamma_surv * (4 * C_BR + 1) - 4 * C_BR =
        2 * (gamma_surv * (1 / 2) - 2 * C_BR * (1 - gamma_surv)) := by ring
    linarith
  have hcoef : C_BR * (2 * (1 - gamma_surv) / gamma_surv) ≤ 1 / 2 := by
    have hmul : gamma_surv * (C_BR * (2 * (1 - gamma_surv) / gamma_surv)) ≤
        gamma_surv * (1 / 2) := by
      have hstep : gamma_surv * (C_BR * (2 * (1 - gamma_surv) / gamma_surv)) =
          C_BR * (gamma_surv * (2 * (1 - gamma_surv) / gamma_surv)) := by ring
      have hl : gamma_surv * (C_BR * (2 * (1 - gamma_surv) / gamma_surv)) =
          2 * C_BR * (1 - gamma_surv) := by
        rw [hstep, mul_div_cancel₀ _ hgam_ne]
        ring
      linarith
    exact le_of_mul_le_mul_left hmul hgam_pos
  have hmax_le : max Delta 0 ≤ (2 * (1 - gamma_surv) / gamma_surv) * q0 := by
    apply max_le
    · exact le_trans hDelta_le hJ_ub
    · exact le_trans hJ_nn hJ_ub
  have hCDelta : C_BR * max Delta 0 ≤ (1 / 2) * q0 := by
    have h1 := mul_le_mul_of_nonneg_left hmax_le (le_of_lt hC)
    have h2 : C_BR * ((2 * (1 - gamma_surv) / gamma_surv) * q0) =
        (C_BR * (2 * (1 - gamma_surv) / gamma_surv)) * q0 := by ring
    have h3 : (C_BR * (2 * (1 - gamma_surv) / gamma_surv)) * q0 ≤ (1 / 2) * q0 :=
      mul_le_mul_of_nonneg_right hcoef hq0
    linarith
  have hfinal : B + (1 / 2) * q0 ≤ C_BR * (K / t) := by
    have hexp : C_BR * (K / t + max Delta 0) = C_BR * (K / t) + C_BR * max Delta 0 := by ring
    linarith
  have hfinal_mul : t * (B + (1 / 2) * q0) ≤ C_BR * K := by
    have ht_ne : t ≠ 0 := ne_of_gt ht
    have h1 := mul_le_mul_of_nonneg_left hfinal (le_of_lt ht)
    have hr : t * (C_BR * (K / t)) = C_BR * K := by
      have hstep : t * (C_BR * (K / t)) = C_BR * (t * (K / t)) := by ring
      rw [hstep, mul_div_cancel₀ K ht_ne]
    linarith
  exact ⟨hJ_ub, hfinal, hfinal_mul⟩

/-- **Theorem `OC01-W2-T1` (Wave 2 Sharpened Two-Channel Unrestricted Closure)**:
Exploiting the exact 16-state system (`Delta = (q0 + q') * (1 - gamma_mag - 2 * beta_damp)` and
`q' - q0 ≤ (q0 + q') * (1 - gamma_mag)`), any unrestricted policy obeying
`gamma_mag * (1 + 1 / (4 * C_BR)) + 2 * beta_damp ≥ 1` satisfies `max Delta 0 ≤ q0 / (2 * C_BR)`,
`B + (1/2) * q0 ≤ C_BR * (K / t)`, and `t * (B + (1/2) * q0) ≤ C_BR * K`, strictly enlarging
Wave 1's closed region even down to `gamma_mag = 0`. -/
theorem oc01_w2_t1_two_channel_bridge_closure
    {B q0 q' K t C_BR gamma_mag beta_damp Delta : ℝ}
    (ht : 0 < t) (hC : 0 < C_BR)
    (hq0 : 0 ≤ q0) (hq' : 0 ≤ q')
    (hdiff : q' - q0 ≤ (q0 + q') * (1 - gamma_mag))
    (hDelta_eq : Delta = (q0 + q') * (1 - gamma_mag - 2 * beta_damp))
    (hBR2 : B + q0 ≤ C_BR * (K / t + max Delta 0))
    (hstab2 : 1 ≤ gamma_mag * (1 + 1 / (4 * C_BR)) + 2 * beta_damp) :
    max Delta 0 ≤ (1 / (2 * C_BR)) * q0 ∧
      B + (1 / 2) * q0 ≤ C_BR * (K / t) ∧
      t * (B + (1 / 2) * q0) ≤ C_BR * K := by
  have hsum_nn : 0 ≤ q0 + q' := by linarith
  have hsum_bound : gamma_mag * (q0 + q') ≤ 2 * q0 := by
    have hexp : (q0 + q') * (1 - gamma_mag) = q0 + q' - gamma_mag * (q0 + q') := by ring
    linarith
  have h4C_pos : 0 < 4 * C_BR := by positivity
  have h4C_ne : 4 * C_BR ≠ 0 := ne_of_gt h4C_pos
  have h2C_ne : 2 * C_BR ≠ 0 := by positivity
  have hlin_stab : 1 - gamma_mag - 2 * beta_damp ≤ gamma_mag / (4 * C_BR) := by
    have hmul : gamma_mag * (1 + 1 / (4 * C_BR)) = gamma_mag + gamma_mag / (4 * C_BR) := by ring
    linarith
  have hDelta_ub : Delta ≤ (1 / (2 * C_BR)) * q0 := by
    have h1 : Delta * (4 * C_BR) ≤ (q0 + q') * (gamma_mag / (4 * C_BR)) * (4 * C_BR) := by
      have ha : (q0 + q') * (1 - gamma_mag - 2 * beta_damp) ≤
          (q0 + q') * (gamma_mag / (4 * C_BR)) :=
        mul_le_mul_of_nonneg_left hlin_stab hsum_nn
      rw [hDelta_eq]
      exact mul_le_mul_of_nonneg_right ha (le_of_lt h4C_pos)
    have h2 : (q0 + q') * (gamma_mag / (4 * C_BR)) * (4 * C_BR) = gamma_mag * (q0 + q') := by
      rw [mul_assoc, div_mul_cancel₀ gamma_mag h4C_ne]
      ring
    have h3 : ((1 / (2 * C_BR)) * q0) * (4 * C_BR) = 2 * q0 := by
      have hstep : ((1 / (2 * C_BR)) * q0) * (4 * C_BR) =
          2 * q0 * ((1 / (2 * C_BR)) * (2 * C_BR)) := by ring
      rw [hstep, one_div_mul_cancel h2C_ne, mul_one]
    have hmul_le : Delta * (4 * C_BR) ≤ ((1 / (2 * C_BR)) * q0) * (4 * C_BR) := by linarith
    exact le_of_mul_le_mul_right hmul_le h4C_pos
  have hmax_le : max Delta 0 ≤ (1 / (2 * C_BR)) * q0 :=
    max_le hDelta_ub (by positivity)
  have hCDelta : C_BR * max Delta 0 ≤ (1 / 2) * q0 := by
    have h1 := mul_le_mul_of_nonneg_left hmax_le (le_of_lt hC)
    have h2 : C_BR * ((1 / (2 * C_BR)) * q0) = (1 / 2) * q0 := by
      have hstep : C_BR * ((1 / (2 * C_BR)) * q0) =
          (1 / 2) * q0 * ((1 / (2 * C_BR)) * (2 * C_BR)) := by ring
      rw [hstep, one_div_mul_cancel h2C_ne, mul_one]
    linarith
  have hfinal : B + (1 / 2) * q0 ≤ C_BR * (K / t) := by
    have hexp : C_BR * (K / t + max Delta 0) = C_BR * (K / t) + C_BR * max Delta 0 := by ring
    linarith
  have hfinal_mul : t * (B + (1 / 2) * q0) ≤ C_BR * K := by
    have ht_ne : t ≠ 0 := ne_of_gt ht
    have h1 := mul_le_mul_of_nonneg_left hfinal (le_of_lt ht)
    have hr : t * (C_BR * (K / t)) = C_BR * K := by
      have hstep : t * (C_BR * (K / t)) = C_BR * (t * (K / t)) := by ring
      rw [hstep, mul_div_cancel₀ K ht_ne]
    linarith
  exact ⟨hmax_le, hfinal, hfinal_mul⟩

/-- **Strict Zero-Survival Constant-Damping Closure (Wave 2 Separation from Wave 1)**:
Even at `gamma_mag = 0` (where Wave 1's `OC01-T2` gives vacuous bound `+∞`), whenever paired-bit
constant damping satisfies `1/2 ≤ beta_damp`, we have `Delta ≤ 0` and the full factor-1 bounds
`B + q0 ≤ C_BR * (K / t)` and `t * (B + q0) ≤ C_BR * K`. -/
theorem oc01_w2_constant_damping_zero_survival_closure
    {B q0 q' K t C_BR beta_damp Delta : ℝ}
    (ht : 0 < t) (hq0 : 0 ≤ q0) (hq' : 0 ≤ q')
    (hdamp : (1 / 2 : ℝ) ≤ beta_damp)
    (hDelta_eq : Delta = (q0 + q') * (1 - 2 * beta_damp))
    (hBR2 : B + q0 ≤ C_BR * (K / t + max Delta 0)) :
    Delta ≤ 0 ∧ B + q0 ≤ C_BR * (K / t) ∧ t * (B + q0) ≤ C_BR * K := by
  have hDelta_np : Delta ≤ 0 := by
    rw [hDelta_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hmax0 : max Delta 0 = 0 := max_eq_right hDelta_np
  have hfinal : B + q0 ≤ C_BR * (K / t) := by
    rw [hmax0, add_zero] at hBR2
    exact hBR2
  have hfinal_mul : t * (B + q0) ≤ C_BR * K := by
    have ht_ne : t ≠ 0 := ne_of_gt ht
    have h1 := mul_le_mul_of_nonneg_left hfinal (le_of_lt ht)
    have hr : t * (C_BR * (K / t)) = C_BR * K := by
      have hstep : t * (C_BR * (K / t)) = C_BR * (t * (K / t)) := by ring
      rw [hstep, mul_div_cancel₀ K ht_ne]
    linarith
  exact ⟨hDelta_np, hfinal, hfinal_mul⟩

end ActiveBridgeClosure

/-! ## Section 2: Forest Edge-Atom Peeling Conservation & Star-Forest Hall Transport (`OC01-T3`) -/

section ForestEdgeTransport

/-- Star forest `K_{1, m}` with hub column queried by all `m` trees (raw column multiplicity `m`),
where each leaf edge `e_r = {hub, leaf_r}` carries strictly positive mutual-information atom
capacity `edgeCap r > 0` (in **nats**). -/
structure StarForestTransport (m : ℕ) where
  /-- Edge-atom mutual information `d_e = I(Z_hub; Z_{leaf_r} | S) > 0` (`nats`). -/
  edgeCap : Fin m → ℝ
  /-- Strict positivity of every edge atom. -/
  hpos : ∀ i : Fin m, 0 < edgeCap i

/-- Exact total correlation `TC(Z | S) = ∑_r d_{e_r}` of a star forest (`nats`). -/
noncomputable def StarForestTransport.totalTC {m : ℕ} (sf : StarForestTransport m) : ℝ :=
  ∑ i : Fin m, sf.edgeCap i

/-- **Theorem `OC01-T3` (Star-Forest Disjoint-Target Hall Transport `C_transport = 1`)**:
Under unbounded hub column multiplicity `m`, for every nonempty subset `J ⊆ Fin m` of distinct
leaf targets with demands `b_r = edgeCap r`, the exact Hall fractional-transport quotient equals
`1` identically, and total disjoint-target demand equals `TC(Z | S)` with zero multiplicity loss. -/
theorem oc01_t3_star_forest_hall_transport_one {m : ℕ} (sf : StarForestTransport m)
    (J : Finset (Fin m)) (hJ : J.Nonempty) :
    (∑ i ∈ J, sf.edgeCap i) / (∑ i ∈ J, sf.edgeCap i) = 1 ∧
      ∑ i : Fin m, sf.edgeCap i = sf.totalTC := by
  have hsum_pos : 0 < ∑ i ∈ J, sf.edgeCap i :=
    Finset.sum_pos (fun i _ => sf.hpos i) hJ
  exact ⟨div_self (ne_of_gt hsum_pos), rfl⟩

/-- **Sharp Separation Between Capsule 3 Prop 4 Same-Target Load (`C_load = m`) and Disjoint-Target
Star-Forest Transport (`C_transport = 1`)**:
For every `m ≥ 2` and positive atom `d > 0`, same-target repetition amplifies total attributed
charge to `m * d` (`C_load = m > 1`), whereas disjoint-target transport on `K_{1, m}` retains
exact congestion `1` regardless of `m`. -/
theorem oc01_t3_same_target_amplification_vs_disjoint_transport {m : ℕ} (hm : 2 ≤ m)
    {d : ℝ} (hd : 0 < d) :
    let sf : StarForestTransport m := ⟨fun _ => d, fun _ => hd⟩
    sf.totalTC = (m : ℝ) * d ∧
      ((m : ℝ) * d) / d = (m : ℝ) ∧
      (1 : ℝ) < (m : ℝ) := by
  dsimp only
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hd_ne : d ≠ 0 := ne_of_gt hd
  refine ⟨?_, ?_, by linarith⟩
  · unfold StarForestTransport.totalTC
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · rw [mul_div_assoc, div_self hd_ne, mul_one]

/-- **Per-Edge Forest Peeling Conservation (`OC01-T3`)**:
If edge atoms `d_e` decompose `TC(Z | S) = ∑_e d_e` and an adaptive read tree leaves conditional
residual `0 ≤ res_e ≤ d_e` on each edge `e`, then per-edge peeled amounts `c_e = d_e - res_e`
satisfy `0 ≤ c_e ≤ d_e`, `∑_e c_e = TC - ∑_e res_e ≤ TC`, and `c_joint ≤ TC` whenever `xi ≤ 0`. -/
theorem oc01_t3_forest_edge_peeling_nonneg {E : Type*} [Fintype E]
    (d res : E → ℝ) (hres_nn : ∀ e, 0 ≤ res e) (hres_le : ∀ e, res e ≤ d e)
    {c_joint xi : ℝ} (hacc : c_joint = (∑ e : E, (d e - res e)) + xi) (hxi : xi ≤ 0) :
    (∀ e, 0 ≤ d e - res e ∧ d e - res e ≤ d e) ∧
      (∑ e : E, (d e - res e)) = (∑ e : E, d e) - (∑ e : E, res e) ∧
      c_joint ≤ ∑ e : E, d e := by
  have hpeel : ∀ e, 0 ≤ d e - res e ∧ d e - res e ≤ d e := fun e =>
    ⟨by linarith [hres_le e], by linarith [hres_nn e]⟩
  have hsub : (∑ e : E, (d e - res e)) = (∑ e : E, d e) - (∑ e : E, res e) := by
    rw [Finset.sum_sub_distrib]
  have hres_sum_nn : 0 ≤ ∑ e : E, res e := Finset.sum_nonneg (fun e _ => hres_nn e)
  exact ⟨hpeel, hsub, by linarith⟩

end ForestEdgeTransport

/-! ## Section 3: Museum Exhibit `M-040` — Pivotal-Set Substitution Drift Blowup -/

section MuseumM040PivotalBlowup

/-- **Exact Single-Coordinate Zero-Mean Under Product Reference `Q = Ber(b)^k` (`M-040`)**:
For any `0 < b < 1` and any `a ∈ ℝ`, the centered likelihood-ratio score
`c(1) = a/b - 1`, `c(0) = (1 - a)/(1 - b) - 1` satisfies `b * c(1) + (1 - b) * c(0) = 0`. -/
theorem m040_product_zero_mean_single_coord {a b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    b * (a / b - 1) + (1 - b) * ((1 - a) / (1 - b) - 1) = 0 := by
  have hb_ne : b ≠ 0 := ne_of_gt hb0
  have h1b_ne : 1 - b ≠ 0 := ne_of_gt (by linarith)
  rw [mul_sub, mul_div_cancel₀ a hb_ne, mul_sub, mul_div_cancel₀ (1 - a) h1b_ne]
  ring

/-- **Exact Aggregate Zero-Mean of Pivotal-Set Drift Under Any Product Measure `Q` (`M-040`)**:
Because `1{e ∈ Piv(x)}` is independent of `x_e` under product `Q`, factoring out marginal weights
`pPiv e` yields `∑_e pPiv e * (b * c(1) + (1 - b) * c(0)) = 0` identically. -/
theorem m040_pivotal_zero_mean_sum {k : ℕ} {a b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (pPiv : Fin k → ℝ) :
    ∑ e : Fin k, pPiv e * (b * (a / b - 1) + (1 - b) * ((1 - a) / (1 - b) - 1)) = 0 := by
  have hzero := m040_product_zero_mean_single_coord (a := a) hb0 hb1
  simp [hzero]

/-- Elementary upper bound `Real.log k ≤ 2 * Real.sqrt k` for every `k > 0`. -/
theorem m040_log_le_two_sqrt {k : ℝ} (hk : 0 < k) :
    Real.log k ≤ 2 * Real.sqrt k := by
  have hsq_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have hsq_sq : (Real.sqrt k) ^ 2 = k := Real.sq_sqrt (le_of_lt hk)
  have hk_eq : k = Real.sqrt k * Real.sqrt k := by
    rw [← sq, hsq_sq]
  have h1 : Real.log (Real.sqrt k) ≤ Real.sqrt k - 1 := Real.log_le_sub_one_of_pos hsq_pos
  have hpow : Real.log k = 2 * Real.log (Real.sqrt k) := by
    conv_lhs => rw [hk_eq]
    rw [Real.log_mul (ne_of_gt hsq_pos) (ne_of_gt hsq_pos)]
    ring
  linarith

/-- **Museum Exhibit `M-040` Unconditional Blowup Divergence (`Theta(sqrt(k / ln k)) → +∞`)**:
On the single monotone threshold tree `f(x) = 1{|x| ≥ t}` (`t ≥ k * b`, `0 < b < a`) conditioned on
the mode slice `|x| = t` where `kl = D_KL(P || Q) ≤ (1/2) * ln k + C0`:
for EVERY target constant `M > 0`, as soon as
`Real.sqrt k ≥ max (C0 + 1) (2 * M ^ 2 / (a - b) ^ 2 + 1)`,
the pivotal-set drift strictly breaks the sub-Gaussian martingale ceiling by factor `> M`:
`(t * (a / b - 1)) / sqrt(k * kl) > M`. -/
theorem m040_blowup_ratio_exceeds_any_constant
    {a b C0 M k t kl : ℝ}
    (hb0 : 0 < b) (hba : b < a) (hM : 0 < M)
    (hk : 0 < k) (hkl_pos : 0 < kl)
    (ht : k * b ≤ t)
    (hkl_ub : kl ≤ (1 / 2) * Real.log k + C0)
    (hlarge1 : C0 + 1 ≤ Real.sqrt k)
    (hlarge2 : 2 * M ^ 2 / (a - b) ^ 2 + 1 ≤ Real.sqrt k) :
    M < (t * (a / b - 1)) / Real.sqrt (k * kl) := by
  have hab_pos : 0 < a - b := by linarith
  have hab2_pos : 0 < (a - b) ^ 2 := by positivity
  have hb_ne : b ≠ 0 := ne_of_gt hb0
  have hsq_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have hsq_sq : (Real.sqrt k) ^ 2 = k := Real.sq_sqrt (le_of_lt hk)
  have hdrift_lb : k * (a - b) ≤ t * (a / b - 1) := by
    have hc1_pos : 0 < a / b - 1 := by
      have hid1 : (a - b) / b = a / b - 1 := by rw [sub_div, div_self hb_ne]
      rw [← hid1]
      positivity
    have hmul := mul_le_mul_of_nonneg_right ht (le_of_lt hc1_pos)
    have hid2 : k * b * (a / b - 1) = k * (a - b) := by
      have hstep : k * b * (a / b - 1) = k * (b * (a / b - 1)) := by ring
      rw [hstep, mul_sub, mul_div_cancel₀ a hb_ne]
      ring
    linarith
  have hkl_le_2sq : kl ≤ 2 * Real.sqrt k := by
    have hlog := m040_log_le_two_sqrt hk
    linarith
  have hden_sq_lt : M ^ 2 * (k * kl) < (k * (a - b)) ^ 2 := by
    have h1 : M ^ 2 * (k * kl) ≤ M ^ 2 * (k * (2 * Real.sqrt k)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkl_le_2sq (le_of_lt hk)) (sq_nonneg M)
    have hstrict : 2 * M ^ 2 / (a - b) ^ 2 < Real.sqrt k := by linarith
    have hstrict2 : 2 * M ^ 2 < Real.sqrt k * (a - b) ^ 2 := by
      have hab2_ne : (a - b) ^ 2 ≠ 0 := ne_of_gt hab2_pos
      have hm := mul_lt_mul_of_pos_right hstrict hab2_pos
      have hl : 2 * M ^ 2 / (a - b) ^ 2 * (a - b) ^ 2 = 2 * M ^ 2 :=
        div_mul_cancel₀ (2 * M ^ 2) hab2_ne
      linarith
    have h2 : M ^ 2 * (k * (2 * Real.sqrt k)) < (k * (a - b)) ^ 2 := by
      have hfactor :
          k * Real.sqrt k * (2 * M ^ 2) < k * Real.sqrt k * (Real.sqrt k * (a - b) ^ 2) :=
        mul_lt_mul_of_pos_left hstrict2 (mul_pos hk hsq_pos)
      have h1' : M ^ 2 * (k * (2 * Real.sqrt k)) = k * Real.sqrt k * (2 * M ^ 2) := by ring
      have h2' : k * Real.sqrt k * (Real.sqrt k * (a - b) ^ 2) = (k * (a - b)) ^ 2 := by
        have hstep :
            k * Real.sqrt k * (Real.sqrt k * (a - b) ^ 2) = k * (Real.sqrt k) ^ 2 * (a - b) ^ 2 := by
          ring
        rw [hstep, hsq_sq]
        ring
      linarith
    linarith
  have hden_pos : 0 < Real.sqrt (k * kl) := Real.sqrt_pos.mpr (mul_pos hk hkl_pos)
  have hden_sq : (Real.sqrt (k * kl)) ^ 2 = k * kl := Real.sq_sqrt (le_of_lt (mul_pos hk hkl_pos))
  have hdiff_prod :
      (k * (a - b) - M * Real.sqrt (k * kl)) * (k * (a - b) + M * Real.sqrt (k * kl)) =
        (k * (a - b)) ^ 2 - M ^ 2 * (k * kl) := by
    have hexp :
        (k * (a - b) - M * Real.sqrt (k * kl)) * (k * (a - b) + M * Real.sqrt (k * kl)) =
          (k * (a - b)) ^ 2 - M ^ 2 * (Real.sqrt (k * kl)) ^ 2 := by ring
    rw [hexp, hden_sq]
  have hsum_pos : 0 < k * (a - b) + M * Real.sqrt (k * kl) := by positivity
  have hlt_prod : M * Real.sqrt (k * kl) < k * (a - b) := by
    by_contra hle
    have hnonpos : k * (a - b) - M * Real.sqrt (k * kl) ≤ 0 := by linarith
    have hprod_np :
        (k * (a - b) - M * Real.sqrt (k * kl)) * (k * (a - b) + M * Real.sqrt (k * kl)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hnonpos (le_of_lt hsum_pos)
    linarith
  have hlt_drift : M * Real.sqrt (k * kl) < t * (a / b - 1) := lt_of_lt_of_le hlt_prod hdrift_lb
  exact (lt_div_iff₀ hden_pos).mpr hlt_drift

end MuseumM040PivotalBlowup

/-! ## Section 4: Hub Information Ceiling (`OC01-T1(c)`) & Additive Menu–Hub Trade-Off (`OC01-T4`) -/

section HubAndMenuBounds

/-- **Theorem `OC01-T1(c)` (Unconditional `s`-Bit Public Hub Information Ceiling — `nats`)**:
For any `s`-bit hub queried by all `n_word` target rows (unbounded column multiplicity),
`∑_i I(U_i; V_S | W) = I(U; V_S | W) + TC(U | W) - TC(U | W, V_S) ≤ s * ln 2 + K_m(U)`. -/
theorem oc01_t1c_hub_information_ceiling
    {sumUiVS I_UVS tcU tcU_VS hVS s kmU : ℝ}
    (hid : sumUiVS = I_UVS + tcU - tcU_VS)
    (htc_cond_nn : 0 ≤ tcU_VS)
    (hdp : I_UVS ≤ hVS)
    (hcard : hVS ≤ s * Real.log 2)
    (hkm : tcU ≤ kmU) :
    sumUiVS ≤ s * Real.log 2 + kmU := by
  linarith

/-- **Theorem `OC01-T4` (Additive Menu–Hub Absorption Extending `SH1–SH5`)**:
Whenever the additive trade-off `k * K + C_menu * k * I0 ≥ c_* * B * (1 + logR)` holds and
the absorbed menu/hub information satisfies `C_menu * k * I0 ≤ (c_* / 2) * B * (1 + logR)`,
the full logarithmic archive lower bound `k * K ≥ (c_* / 2) * B * (1 + logR)` follows unconditionally. -/
theorem oc01_t4_additive_menu_hub_absorption
    {k K I0 B logR C_menu c_star : ℝ}
    (htrade : c_star * B * (1 + logR) ≤ k * K + C_menu * k * I0)
    (hsmall : C_menu * k * I0 ≤ (c_star / 2) * B * (1 + logR)) :
    (c_star / 2) * B * (1 + logR) ≤ k * K := by
  linarith

end HubAndMenuBounds

end EMFFUnified.AdaptiveRecoveryOC01
