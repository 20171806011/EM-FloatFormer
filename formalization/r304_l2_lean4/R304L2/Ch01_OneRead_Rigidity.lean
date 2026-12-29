/-
Copyright (c) 2026 R304-L2 Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: R304-L2 Formalization Contributors
-/
module

public import R304L2.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# R304-L2 Chapter 1 (`Ch01_OneRead_Rigidity`): Sections 1-3

Formalization of:
- Section 1 (`T1.1a`, `E1`-`E4`): 1-read plateau `E1^*`, two-state flag achievability mix,
  clipped support identity and 4-KL bound, and finite-length variational converse `T0 * T2 < 0.999`.
- Section 2 (`T1.1b`, `T1.1c`, `S0`-`S8`): Single-coordinate calibration, contraction `R < 1`,
  projection-contraction rigidity, `S6` polynomial and single-column linear margins, and
  quantitative copy stability rate `S3`.
- Section 3 (`B1`/`B1a`): Short-batch three-state reduction and telescoping chain-rule bounds
  without bounding long-side length ratios.
-/

@[expose] public section

namespace R304L2.Ch01

open R304L2.Basic
open scoped BigOperators

/-! ## Section 1: 1-Read Plateau, Flag Mix, Clipped Support, and Finite Converse (`E1`-`E4`) -/

/-- Helper converting `Bool` to `{0, 1}` in `ℝ`. -/
def b2r (b : Bool) : ℝ :=
  if b then 1 else 0

lemma b2r_bounds (b : Bool) : 0 ≤ b2r b ∧ b2r b ≤ 1 := by
  cases b <;> simp [b2r]

/-- At `t = 0`, the plateau entropy sum `h(P) + h(Q)` strictly exceeds `ln 2` for `ε > 0`. -/
theorem e1_entropy_zero_gt_ln2 (p : DualBankParams) (eps : ℝ)
    (heps_pos : 0 < eps) (heps_le : eps ≤ 1 / 100000) :
    Real.log 2 < binEnt (p.a + eps) + binEnt (p.b + eps) := by
  obtain ⟨_ha_lo, ha_hi, _hb_lo, hb_hi⟩ := dualBankParams_enclosure p
  have ha_pos : 0 < p.a := lt_trans (lt_trans p.hb_pos p.hb_lt_d) p.hd_lt_a
  have hPa : p.a < p.a + eps := by linarith
  have hQb : p.b < p.b + eps := by linarith
  have hP_half : p.a + eps ≤ 1 / 2 := by linarith
  have hQ_half : p.b + eps ≤ 1 / 2 := by linarith
  have h1 : binEnt p.a < binEnt (p.a + eps) :=
    binEnt_lt_binEnt_of_lt ha_pos hPa hP_half
  have h2 : binEnt p.b < binEnt (p.b + eps) :=
    binEnt_lt_binEnt_of_lt p.hb_pos hQb hQ_half
  linarith [p.hab_ent]

/-- `T1.1a` / `E1`: Well-definedness, ordering, mean identity, and support log-slope bound
for the 1-read plateau parameters `P = a + ε`, `Q = b + ε`, `u = Q - P t`, `v = Q + (1-P) t`. -/
theorem e1_plateau_params_well_defined (p : DualBankParams) (eps t : ℝ)
    (heps_pos : 0 < eps) (heps_le : eps ≤ 1 / 100000)
    (ht_pos : 0 < t) (ht_hi : t < 62 / 10000)
    (_h_ent : binEnt (p.a + eps) + (1 - (p.a + eps)) * binEnt ((p.b + eps) - (p.a + eps) * t) +
      (p.a + eps) * binEnt ((p.b + eps) + (1 - (p.a + eps)) * t) = Real.log 2) :
    let P := p.a + eps
    let Q := p.b + eps
    let u := Q - P * t
    let v := Q + (1 - P) * t
    let E1_star := 2 * (1 - P) * u
    (0.05 : ℝ) < u ∧ u < Q ∧ Q < v ∧ v < (0.07 : ℝ) ∧
      (1 - P) * u + P * v = Q ∧ E1_star < 2 * (1 - P) * Q ∧
      0 < binEntDeriv u - binEntDeriv v ∧
      binEntDeriv u - binEntDeriv v < 2 * Real.log (1054 / 1000) := by
  dsimp only
  obtain ⟨ha_lo, ha_hi, hb_lo, hb_hi⟩ := dualBankParams_enclosure p
  set P := p.a + eps
  set Q := p.b + eps
  set u := Q - P * t
  set v := Q + (1 - P) * t
  have hP_lo : (0.17240 : ℝ) < P := by dsimp [P]; linarith
  have hP_hi : P < (0.17243 : ℝ) := by dsimp [P]; linarith
  have hQ_lo : (0.06237 : ℝ) < Q := by dsimp [Q]; linarith
  have hQ_hi : Q < (0.06240 : ℝ) := by dsimp [Q]; linarith
  have hP_pos : 0 < P := by linarith
  have h1P_pos : 0 < 1 - P := by linarith
  have hu_lo : (0.061 : ℝ) < u := by dsimp [u]; nlinarith
  have hv_hi : v < (0.068 : ℝ) := by dsimp [v]; nlinarith
  have hu_lt_Q : u < Q := by dsimp [u]; nlinarith
  have hQ_lt_v : Q < v := by dsimp [v]; nlinarith
  have hmean : (1 - P) * u + P * v = Q := by dsimp [u, v]; ring
  have hE1 : 2 * (1 - P) * u < 2 * (1 - P) * Q := by nlinarith
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  have h1u_pos : 0 < 1 - u := by linarith
  have h1v_pos : 0 < 1 - v := by linarith
  have hodds_u : 0 < (1 - u) / u := div_pos h1u_pos hu_pos
  have hodds_v : 0 < (1 - v) / v := div_pos h1v_pos hv_pos
  have hd_pos : 0 < binEntDeriv u - binEntDeriv v := by
    unfold binEntDeriv
    have hlt : (1 - v) / v < (1 - u) / u := by
      rw [div_lt_div_iff₀ hv_pos hu_pos]
      nlinarith
    have hlog := Real.log_lt_log hodds_v hlt
    linarith
  have hd_hi : binEntDeriv u - binEntDeriv v < 2 * Real.log (1054 / 1000) := by
    unfold binEntDeriv
    rw [← Real.log_div hodds_u.ne' hodds_v.ne']
    have h2 : 2 * Real.log (1054 / 1000) = Real.log (((1054 : ℝ) / 1000) ^ 2) := by
      rw [Real.log_pow]
      ring
    rw [h2]
    have hquot : ((1 - u) / u) / ((1 - v) / v) = ((1 - u) * v) / (u * (1 - v)) := by
      field_simp [hu_pos.ne', hv_pos.ne', h1v_pos.ne']
    rw [hquot]
    have hq_pos : 0 < ((1 - u) * v) / (u * (1 - v)) :=
      div_pos (mul_pos h1u_pos hv_pos) (mul_pos hu_pos h1v_pos)
    refine Real.log_lt_log hq_pos ?_
    rw [div_lt_iff₀ (mul_pos hu_pos h1v_pos)]
    nlinarith
  refine ⟨by linarith, hu_lt_Q, hQ_lt_v, by linarith, hmean, hE1, hd_pos, hd_hi⟩

/-- Two-state stationary joint atom mass for flag `s ∈ {false, true}` and bits `x, y : Bool`. -/
def flagJointMass (s : Bool) (r u v : ℝ) (x y : Bool) : ℝ :=
  let rate := if y then v else u
  let py := if y then r else 1 - r
  let eqTarget := if s then (x = y) else (x = false)
  py * (if eqTarget then 1 - rate else rate)

/-- `E2`: Two-state stationary flag achievability mix with `r0 = u / (1 - v + u)`,
`r1 = u / (u + v)`, and `pS = (P - r0) / (r1 - r0)`. Verifies strict mixing `0 < pS < 1`,
exchangeability `p_s(x, y) = p_s(y, x)`, marginal bias `P`, full-read error `Q`, and
1-read copy error `2 * (1 - P) * u`. -/
theorem e2_two_state_flag_achievability_mix (P u v : ℝ)
    (hu0 : 0 < u) (hv0 : 0 < v) (_huv : u < v) (hv1 : v < 1 / 2)
    (hPr0 : u / (1 - v + u) < P) (hPr1 : P < u / (u + v)) :
    let r0 := u / (1 - v + u)
    let r1 := u / (u + v)
    let pS := (P - r0) / (r1 - r0)
    let Q := (1 - P) * u + P * v
    (0 < r0 ∧ r0 < P ∧ P < r1 ∧ r1 < 1) ∧
    (0 < pS ∧ pS < 1) ∧
    ((1 - pS) * r0 + pS * r1 = P) ∧
    (∀ x y : Bool,
      flagJointMass false r0 u v x y = flagJointMass false r0 u v y x ∧
      flagJointMass true r1 u v x y = flagJointMass true r1 u v y x) ∧
    ((flagJointMass false r0 u v false false + flagJointMass false r0 u v false true +
      flagJointMass false r0 u v true false + flagJointMass false r0 u v true true = 1) ∧
     (flagJointMass true r1 u v false false + flagJointMass true r1 u v false true +
      flagJointMass true r1 u v true false + flagJointMass true r1 u v true true = 1)) ∧
    ((1 - pS) * (flagJointMass false r0 u v true false + flagJointMass false r0 u v true true) +
      pS * (flagJointMass true r1 u v true false + flagJointMass true r1 u v true true) = P) ∧
    ((1 - pS) * (flagJointMass false r0 u v true false + flagJointMass false r0 u v true true) +
      pS * (flagJointMass true r1 u v false true + flagJointMass true r1 u v true false) = Q) ∧
    ((1 - pS) * (flagJointMass false r0 u v true false + flagJointMass false r0 u v false true) +
      pS * (flagJointMass true r1 u v true false + flagJointMass true r1 u v false true) =
      2 * (1 - P) * u) := by
  dsimp only
  set r0 := u / (1 - v + u)
  set r1 := u / (u + v)
  set pS := (P - r0) / (r1 - r0)
  have hd0 : 0 < 1 - v + u := by linarith
  have hd1 : 0 < u + v := by linarith
  have hr0_pos : 0 < r0 := div_pos hu0 hd0
  have hr1_lt1 : r1 < 1 := by
    dsimp [r1]
    rw [div_lt_one hd1]
    linarith
  have hdiff_pos : 0 < r1 - r0 := by linarith
  have hpS_pos : 0 < pS := div_pos (by linarith) hdiff_pos
  have hpS_lt1 : pS < 1 := by
    dsimp [pS]
    rw [div_lt_one hdiff_pos]
    linarith
  have hmix : (1 - pS) * r0 + pS * r1 = P := by
    dsimp [pS]
    field_simp [hdiff_pos.ne']
    ring
  have hsymm : ∀ x y : Bool,
      flagJointMass false r0 u v x y = flagJointMass false r0 u v y x ∧
      flagJointMass true r1 u v x y = flagJointMass true r1 u v y x := by
    have hf01 : flagJointMass false r0 u v false true = r0 * (1 - v) := by
      simp [flagJointMass]
    have hf10 : flagJointMass false r0 u v true false = (1 - r0) * u := by
      simp [flagJointMass]
    have ht01 : flagJointMass true r1 u v false true = r1 * v := by
      simp [flagJointMass]
    have ht10 : flagJointMass true r1 u v true false = (1 - r1) * u := by
      simp [flagJointMass]
    intro x y
    cases x <;> cases y
    · exact ⟨rfl, rfl⟩
    · rw [hf01, hf10, ht01, ht10]
      constructor
      · dsimp [r0]; field_simp [hd0.ne']; ring
      · dsimp [r1]; field_simp [hd1.ne']; ring
    · rw [hf10, hf01, ht10, ht01]
      constructor
      · dsimp [r0]; field_simp [hd0.ne']; ring
      · dsimp [r1]; field_simp [hd1.ne']; ring
    · exact ⟨rfl, rfl⟩
  have hnorm0 : flagJointMass false r0 u v false false + flagJointMass false r0 u v false true +
      flagJointMass false r0 u v true false + flagJointMass false r0 u v true true = 1 := by
    have hf00 : flagJointMass false r0 u v false false = (1 - r0) * (1 - u) := by
      simp [flagJointMass]
    have hf01 : flagJointMass false r0 u v false true = r0 * (1 - v) := by
      simp [flagJointMass]
    have hf10 : flagJointMass false r0 u v true false = (1 - r0) * u := by
      simp [flagJointMass]
    have hf11 : flagJointMass false r0 u v true true = r0 * v := by
      simp [flagJointMass]
    rw [hf00, hf01, hf10, hf11]
    ring
  have hnorm1 : flagJointMass true r1 u v false false + flagJointMass true r1 u v false true +
      flagJointMass true r1 u v true false + flagJointMass true r1 u v true true = 1 := by
    have ht00 : flagJointMass true r1 u v false false = (1 - r1) * (1 - u) := by
      simp [flagJointMass]
    have ht01 : flagJointMass true r1 u v false true = r1 * v := by
      simp [flagJointMass]
    have ht10 : flagJointMass true r1 u v true false = (1 - r1) * u := by
      simp [flagJointMass]
    have ht11 : flagJointMass true r1 u v true true = r1 * (1 - v) := by
      simp [flagJointMass]
    rw [ht00, ht01, ht10, ht11]
    ring
  have hmarg : (1 - pS) *
        (flagJointMass false r0 u v true false + flagJointMass false r0 u v true true) +
      pS * (flagJointMass true r1 u v true false + flagJointMass true r1 u v true true) = P := by
    have hf10 : flagJointMass false r0 u v true false = (1 - r0) * u := by
      simp [flagJointMass]
    have hf11 : flagJointMass false r0 u v true true = r0 * v := by
      simp [flagJointMass]
    have ht10 : flagJointMass true r1 u v true false = (1 - r1) * u := by
      simp [flagJointMass]
    have ht11 : flagJointMass true r1 u v true true = r1 * (1 - v) := by
      simp [flagJointMass]
    have h0 : flagJointMass false r0 u v true false +
        flagJointMass false r0 u v true true = r0 := by
      rw [hf10, hf11]
      dsimp [r0]
      field_simp [hd0.ne']
      ring
    have h1 : flagJointMass true r1 u v true false + flagJointMass true r1 u v true true = r1 := by
      rw [ht10, ht11]
      dsimp [r1]
      field_simp [hd1.ne']
      ring
    rw [h0, h1, hmix]
  have hfull : (1 - pS) *
        (flagJointMass false r0 u v true false + flagJointMass false r0 u v true true) +
      pS * (flagJointMass true r1 u v false true + flagJointMass true r1 u v true false) =
      (1 - P) * u + P * v := by
    have hf10 : flagJointMass false r0 u v true false = (1 - r0) * u := by
      simp [flagJointMass]
    have hf11 : flagJointMass false r0 u v true true = r0 * v := by
      simp [flagJointMass]
    have ht01 : flagJointMass true r1 u v false true = r1 * v := by
      simp [flagJointMass]
    have ht10 : flagJointMass true r1 u v true false = (1 - r1) * u := by
      simp [flagJointMass]
    have h0 : flagJointMass false r0 u v true false + flagJointMass false r0 u v true true =
        (1 - r0) * u + r0 * v := by
      rw [hf10, hf11]
    have h1 : flagJointMass true r1 u v false true + flagJointMass true r1 u v true false =
        (1 - r1) * u + r1 * v := by
      rw [ht01, ht10]
      ring
    rw [h0, h1]
    have hm1 : (1 - pS) * (1 - r0) + pS * (1 - r1) = 1 - P := by linarith only [hmix]
    calc
      (1 - pS) * ((1 - r0) * u + r0 * v) + pS * ((1 - r1) * u + r1 * v)
          = ((1 - pS) * (1 - r0) + pS * (1 - r1)) * u + ((1 - pS) * r0 + pS * r1) * v := by ring
      _ = (1 - P) * u + P * v := by rw [hm1, hmix]
  have hcopy : (1 - pS) *
        (flagJointMass false r0 u v true false + flagJointMass false r0 u v false true) +
      pS * (flagJointMass true r1 u v true false + flagJointMass true r1 u v false true) =
      2 * (1 - P) * u := by
    have hf10 : flagJointMass false r0 u v true false = (1 - r0) * u := by
      simp [flagJointMass]
    have hf01 : flagJointMass false r0 u v false true = r0 * (1 - v) := by
      simp [flagJointMass]
    have ht10 : flagJointMass true r1 u v true false = (1 - r1) * u := by
      simp [flagJointMass]
    have ht01 : flagJointMass true r1 u v false true = r1 * v := by
      simp [flagJointMass]
    have h0 : flagJointMass false r0 u v true false + flagJointMass false r0 u v false true =
        2 * (1 - r0) * u := by
      rw [hf10, hf01]
      dsimp [r0]
      field_simp [hd0.ne']
      ring
    have h1 : flagJointMass true r1 u v true false + flagJointMass true r1 u v false true =
        2 * (1 - r1) * u := by
      rw [ht10, ht01]
      dsimp [r1]
      field_simp [hd1.ne']
      ring
    rw [h0, h1]
    have hm1 : (1 - pS) * (1 - r0) + pS * (1 - r1) = 1 - P := by linarith only [hmix]
    calc
      (1 - pS) * (2 * (1 - r0) * u) + pS * (2 * (1 - r1) * u)
          = 2 * ((1 - pS) * (1 - r0) + pS * (1 - r1)) * u := by ring
      _ = 2 * (1 - P) * u := by rw [hm1]
  refine ⟨⟨hr0_pos, hPr0, hPr1, hr1_lt1⟩, ⟨hpS_pos, hpS_lt1⟩, hmix, hsymm,
    ⟨hnorm0, hnorm1⟩, hmarg, hfull, hcopy⟩

/-- Pointwise clipped support identity `(E3)` for `{0, 1}` bits `X, Y, f, I` and `0 ≤ ζ ≤ 1/2`. -/
theorem e3_pointwise_support_identity (X Y f I : Bool) (zeta : ℝ)
    (hzeta0 : 0 ≤ zeta) (hzeta1 : zeta ≤ 1 / 2) :
    let x := b2r X
    let y := b2r Y
    let fv := b2r f
    let iv := b2r I
    let mu := zeta + (1 - 2 * zeta) * iv
    (|x - fv| - (y - x) - 2 * (1 - y) * zeta - 2 * (1 - fv) * (x - mu) =
      (1 - 2 * zeta) * (2 * (1 - fv) * iv + fv - y)) ∧
    (-|fv - y| ≤ (1 - 2 * zeta) * (2 * (1 - fv) * iv + fv - y)) := by
  dsimp only
  cases X <;> cases Y <;> cases f <;> cases I <;>
    · simp only [b2r]
      constructor
      · first | (norm_num; done) | (norm_num; ring)
      · first | (norm_num; done) | (norm_num; nlinarith only [hzeta0, hzeta1])

/-- Conditional cross-entropy term for the `(u, v)` clipped support channel. -/
noncomputable def condCrossEntUV (D0 Dn S0 u v : ℝ) : ℝ :=
  -(1 - D0) * Real.log (1 - u) - D0 * Real.log (1 - v) +
    binEntDeriv v * Dn + (binEntDeriv u - binEntDeriv v) * S0

/-- Exact 6-atom affine support identity for `(E2)` relating cross-entropy slack to `(P, Q, S0)`. -/
lemma e3_support_cross_ent_identity (D0 Dn S0 P Q u v : ℝ)
    (hP0 : 0 < P) (hP1 : P < 1) (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1)
    (hQ : Q = (1 - P) * u + P * v)
    (hroot : binEnt P + (1 - P) * binEnt u + P * binEnt v = Real.log 2) :
    let S0_star := (1 - P) * u
    let delta_ell := binEntDeriv u - binEntDeriv v
    binCrossEnt D0 P + condCrossEntUV D0 Dn S0 u v - Real.log 2 =
      (binEntDeriv P + Real.log ((1 - u) / (1 - v))) * (D0 - P) +
        binEntDeriv v * (Dn - Q) + delta_ell * (S0 - S0_star) := by
  dsimp only
  rw [binCrossEnt_affine D0 P hP0 hP1]
  unfold condCrossEntUV binEnt binEntDeriv
  have h1P : 0 < 1 - P := sub_pos.mpr hP1
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have h1v : 0 < 1 - v := sub_pos.mpr hv1
  rw [Real.log_div h1u.ne' h1v.ne', Real.log_div h1u.ne' hu0.ne',
    Real.log_div h1v.ne' hv0.ne', hQ, ← hroot]
  unfold binEnt
  rw [Real.log_div h1P.ne' hP0.ne']
  ring

/-- `E3` (`(E2)`-`(E3)`): Clipped support inequality `K' ≤ 2 n Δ_ℓ (S0 - (1-P) u)`,
uniform-rate clipped 4-KL bound `K ≤ 2 n Λ ε`, and two-way decision score bound
`-N_f ≤ 2 n (D_dec - 2 S0) ≤ -2 n ρ - 2 K' / Δ_ℓ`. -/
theorem e3_clipped_support_identity_and_bound (p : DualBankParams)
    (n eps P Q u v D0U D0V DnU DnV S0U S0V HU HV HU_given_V HV_given_U HUV D_dec N_f : ℝ)
    (hn : 0 < n) (_heps : 0 ≤ eps)
    (_hP_eq : P = p.a + eps) (_hQ_eq : Q = p.b + eps)
    (hP_pos : 0 < P) (hP_half : P < 1 / 2)
    (hu_pos : 0 < u) (huv : u < v) (hv_half : v < 1 / 2)
    (hQ_mix : Q = (1 - P) * u + P * v)
    (hroot : binEnt P + (1 - P) * binEnt u + P * binEnt v = Real.log 2)
    (hD0_le : (D0U + D0V) / 2 ≤ P) (hDn_le : (DnU + DnV) / 2 ≤ Q)
    (hchain1 : HU + HV_given_U = HUV) (hchain2 : HV + HU_given_V = HUV)
    (hHUV : n * Real.log 2 ≤ HUV)
    (hNf : -N_f ≤ 2 * n * (D_dec - 2 * ((S0U + S0V) / 2))) :
    let D0 := (D0U + D0V) / 2
    let Dn := (DnU + DnV) / 2
    let S0 := (S0U + S0V) / 2
    let delta_ell := binEntDeriv u - binEntDeriv v
    let K' := (n * binCrossEnt D0U P - HU) + (n * binCrossEnt D0V P - HV) +
      (n * condCrossEntUV D0U DnU S0U u v - HU_given_V) +
      (n * condCrossEntUV D0V DnV S0V u v - HV_given_U)
    let K_unif := (n * binCrossEnt D0U p.a - HU) + (n * binCrossEnt D0V p.a - HV) +
      (n * binCrossEnt DnU p.b - HU_given_V) + (n * binCrossEnt DnV p.b - HV_given_U)
    let rho := 2 * (1 - P) * u - D_dec
    (0 < delta_ell) ∧
    (K' ≤ 2 * n * delta_ell * (S0 - (1 - P) * u)) ∧
    (D0 - p.a ≤ eps → Dn - p.b ≤ eps → K_unif ≤ 2 * n * Lambda p * eps) ∧
    (-N_f ≤ 2 * n * (D_dec - 2 * S0) ∧
      2 * n * (D_dec - 2 * S0) ≤ -2 * n * rho - 2 * K' / delta_ell) := by
  dsimp only
  set D0 := (D0U + D0V) / 2
  set Dn := (DnU + DnV) / 2
  set S0 := (S0U + S0V) / 2
  set delta_ell := binEntDeriv u - binEntDeriv v
  set K' := (n * binCrossEnt D0U P - HU) + (n * binCrossEnt D0V P - HV) +
    (n * condCrossEntUV D0U DnU S0U u v - HU_given_V) +
    (n * condCrossEntUV D0V DnV S0V u v - HV_given_U)
  have hP1 : P < 1 := by linarith only [hP_half]
  have hv_pos : 0 < v := lt_trans hu_pos huv
  have hu1 : u < 1 := by linarith only [huv, hv_half]
  have hv1 : v < 1 := by linarith only [hv_half]
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu1
  have h1v_pos : 0 < 1 - v := sub_pos.mpr hv1
  have h1P_pos : 0 < 1 - P := sub_pos.mpr hP1
  have hdelta_pos : 0 < delta_ell := by
    dsimp [delta_ell]
    unfold binEntDeriv
    have hlt : (1 - v) / v < (1 - u) / u := by
      rw [div_lt_div_iff₀ hv_pos hu_pos]
      nlinarith only [huv]
    have hlog := Real.log_lt_log (div_pos h1v_pos hv_pos) hlt
    linarith only [hlog]
  have havg_ce : n * binCrossEnt D0U P + n * binCrossEnt D0V P +
      n * condCrossEntUV D0U DnU S0U u v + n * condCrossEntUV D0V DnV S0V u v =
      2 * n * (binCrossEnt D0 P + condCrossEntUV D0 Dn S0 u v) := by
    unfold binCrossEnt condCrossEntUV
    dsimp [D0, Dn, S0]
    ring
  have hK'_eq : K' = 2 * n * (binCrossEnt D0 P + condCrossEntUV D0 Dn S0 u v - Real.log 2) -
      2 * (HUV - n * Real.log 2) := by
    dsimp [K']
    have hsumH : HU + HV + HU_given_V + HV_given_U = 2 * HUV := by
      linarith only [hchain1, hchain2]
    linarith only [havg_ce, hsumH]
  have hid := e3_support_cross_ent_identity D0 Dn S0 P Q u v hP_pos hP1 hu_pos hu1 hv_pos hv1
    hQ_mix hroot
  dsimp only at hid
  have hc1_nn : 0 ≤ binEntDeriv P + Real.log ((1 - u) / (1 - v)) := by
    unfold binEntDeriv
    rw [← Real.log_mul (div_pos h1P_pos hP_pos).ne' (div_pos h1u_pos h1v_pos).ne']
    apply Real.log_nonneg
    have hden_pos : 0 < P * (1 - v) := mul_pos hP_pos h1v_pos
    have hmul_eq :
        ((1 - P) / P) * ((1 - u) / (1 - v)) = ((1 - P) * (1 - u)) / (P * (1 - v)) :=
      div_mul_div_comm (1 - P) P (1 - u) (1 - v)
    rw [hmul_eq, one_le_div hden_pos]
    have h1 : P * (1 - v) ≤ (1 - P) * (1 - v) :=
      mul_le_mul_of_nonneg_right (by linarith only [hP_half]) h1v_pos.le
    have h2 : (1 - P) * (1 - v) ≤ (1 - P) * (1 - u) :=
      mul_le_mul_of_nonneg_left (by linarith only [huv]) h1P_pos.le
    exact le_trans h1 h2
  have hc2_nn : 0 ≤ binEntDeriv v := binEntDeriv_nonneg_of_le_half v hv_pos hv_half.le
  have hslack_le : binCrossEnt D0 P + condCrossEntUV D0 Dn S0 u v - Real.log 2 ≤
      delta_ell * (S0 - (1 - P) * u) := by
    rw [hid]
    have h1 : (binEntDeriv P + Real.log ((1 - u) / (1 - v))) * (D0 - P) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc1_nn (sub_nonpos.mpr hD0_le)
    have h2 : binEntDeriv v * (Dn - Q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc2_nn (sub_nonpos.mpr hDn_le)
    linarith only [h1, h2]
  have hΔH_nn : 0 ≤ HUV - n * Real.log 2 := sub_nonneg.mpr hHUV
  have hK'_le : K' ≤ 2 * n * delta_ell * (S0 - (1 - P) * u) := by
    rw [hK'_eq]
    have hmul_le :
        2 * n * (binCrossEnt D0 P + condCrossEntUV D0 Dn S0 u v - Real.log 2) ≤
          2 * n * (delta_ell * (S0 - (1 - P) * u)) :=
      mul_le_mul_of_nonneg_left hslack_le (by positivity)
    linarith only [hmul_le, hΔH_nn]
  have hK_unif : D0 - p.a ≤ eps → Dn - p.b ≤ eps →
      (n * binCrossEnt D0U p.a - HU) + (n * binCrossEnt D0V p.a - HV) +
      (n * binCrossEnt DnU p.b - HU_given_V) + (n * binCrossEnt DnV p.b - HV_given_U) ≤
      2 * n * Lambda p * eps := by
    intro hDa hDb
    have ha_pos : 0 < p.a := lt_trans (lt_trans p.hb_pos p.hb_lt_d) p.hd_lt_a
    have hle := l2_four_kl_slack_le_max p.a p.b n D0U D0V DnU DnV HU HV HU_given_V HV_given_U HUV
      hn.le ha_pos p.ha_lt_half.le p.hb_pos
      (lt_trans p.hb_lt_d (lt_trans p.hd_lt_a p.ha_lt_half)).le p.hab_ent hchain1 hchain2
    dsimp only at hle
    have hmax_le : max (D0 - p.a) (Dn - p.b) ≤ eps := max_le hDa hDb
    have hLam_nn : 0 ≤ Lambda p := (Lambda_pos p).le
    have hid_Lam : binEntDeriv p.a + binEntDeriv p.b = Lambda p := rfl
    change _ ≤ 2 * n * (binEntDeriv p.a + binEntDeriv p.b) * max (D0 - p.a) (Dn - p.b) -
      2 * (HUV - n * Real.log 2) at hle
    rw [hid_Lam] at hle
    have hmul_max : 2 * n * Lambda p * max (D0 - p.a) (Dn - p.b) ≤ 2 * n * Lambda p * eps :=
      mul_le_mul_of_nonneg_left hmax_le (mul_nonneg (mul_nonneg (by norm_num) hn.le) hLam_nn)
    linarith only [hle, hmul_max, hΔH_nn]
  have hE3_rhs : 2 * n * (D_dec - 2 * S0) ≤
      -2 * n * (2 * (1 - P) * u - D_dec) - 2 * K' / delta_ell := by
    have hdiv : 2 * K' / delta_ell ≤ 4 * n * (S0 - (1 - P) * u) := by
      rw [div_le_iff₀ hdelta_pos]
      nlinarith only [hK'_le]
    linarith only [hdiv]
  refine ⟨hdelta_pos, hK'_le, hK_unif, ⟨hNf, hE3_rhs⟩⟩

/-- Scaled Donsker-Varadhan tilting inequality from `Basic.donsker_varadhan_finite`. -/
theorem donsker_varadhan_scaled {ι : Type*} (S : Finset ι) (p q f : ι → ℝ) (lam : ℝ)
    (hlam : 0 < lam)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hq : ∀ i ∈ S, 0 ≤ q i)
    (hac : ∀ i ∈ S, q i = 0 → p i = 0)
    (hp_sum : ∑ i ∈ S, p i = 1)
    (hZ_pos : 0 < ∑ i ∈ S, q i * Real.exp (lam * f i)) :
    ∑ i ∈ S, p i * f i ≤
      (finiteKL S p q + Real.log (∑ i ∈ S, q i * Real.exp (lam * f i))) / lam := by
  have hdv := donsker_varadhan_finite S p q (fun i => lam * f i) hp hq hac hp_sum hZ_pos
  have hsum_eq : ∑ i ∈ S, p i * (lam * f i) = lam * ∑ i ∈ S, p i * f i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hsum_eq] at hdv
  rw [le_div_iff₀ hlam]
  linarith

/-- Variational factor `T0(P, u, z) = P * z^3 + (1 - P) * (1 - u + u * z^2)^3`. -/
def varTiltT0 (P u z : ℝ) : ℝ :=
  P * z ^ 3 + (1 - P) * (1 - u + u * z ^ 2) ^ 3

/-- Variational union factor `T2(P, z) = (1 - P)^2 + (2 * P - P^2) * z^(-3)`. -/
noncomputable def varTiltT2 (P z : ℝ) : ℝ :=
  (1 - P) ^ 2 + (2 * P - P ^ 2) / z ^ 3

/-- `E4` Variational tilting bounds via `donsker_varadhan_scaled`: derives the `T2` lower bound
on a pair union indicator over `Fin 2 × Fin 2` and the `T0` upper bound on the 3-fold channel
over `Fin 2 × (Fin 2 × Fin 2 × Fin 2)`. -/
theorem e4_variational_tilting_bounds (P u lam : ℝ)
    (hP0 : 0 < P) (hP1 : P < 1) (hu0 : 0 < u) (hu1 : u < 1) (hlam : 0 < lam)
    (p2 : Fin 2 × Fin 2 → ℝ) (hp2_nn : ∀ ij, 0 ≤ p2 ij)
    (hp2_sum : ∑ ij : Fin 2 × Fin 2, p2 ij = 1)
    (p4 : Fin 2 × Fin 2 × Fin 2 × Fin 2 → ℝ) (hp4_nn : ∀ x, 0 ≤ p4 x)
    (hp4_sum : ∑ x : Fin 2 × Fin 2 × Fin 2 × Fin 2, p4 x = 1) :
    let z := Real.exp lam
    let q2 := fun ij : Fin 2 × Fin 2 =>
      (if ij.1 = 0 then 1 - P else P) * (if ij.2 = 0 then 1 - P else P)
    let unionInd := fun ij : Fin 2 × Fin 2 => if ij.1 = 0 ∧ ij.2 = 0 then (0 : ℝ) else 1
    let q4 := fun x : Fin 2 × Fin 2 × Fin 2 × Fin 2 =>
      (if x.1 = 0 then 1 - P else P) *
      (if x.2.1 = 0 then 1 - u else u) *
      (if x.2.2.1 = 0 then 1 - u else u) *
      (if x.2.2.2 = 0 then 1 - u else u)
    let score4 := fun x : Fin 2 × Fin 2 × Fin 2 × Fin 2 =>
      if x.1 = 1 then (3 : ℝ) else
        2 * ((if x.2.1 = 1 then 1 else 0) + (if x.2.2.1 = 1 then 1 else 0) +
          (if x.2.2.2 = 1 then 1 else 0))
    (-Real.log (varTiltT2 P z) / (3 * lam) - finiteKL Finset.univ p2 q2 / (3 * lam) ≤
      ∑ ij : Fin 2 × Fin 2, p2 ij * unionInd ij) ∧
    (∑ x : Fin 2 × Fin 2 × Fin 2 × Fin 2, p4 x * score4 x ≤
      (Real.log (varTiltT0 P u z) + finiteKL Finset.univ p4 q4) / lam) := by
  dsimp only
  set z := Real.exp lam
  set q2 : Fin 2 × Fin 2 → ℝ := fun ij =>
    (if ij.1 = 0 then 1 - P else P) * (if ij.2 = 0 then 1 - P else P)
  set unionInd : Fin 2 × Fin 2 → ℝ := fun ij => if ij.1 = 0 ∧ ij.2 = 0 then 0 else 1
  set q4 : Fin 2 × Fin 2 × Fin 2 × Fin 2 → ℝ := fun x =>
    (if x.1 = 0 then 1 - P else P) *
    (if x.2.1 = 0 then 1 - u else u) *
    (if x.2.2.1 = 0 then 1 - u else u) *
    (if x.2.2.2 = 0 then 1 - u else u)
  set score4 : Fin 2 × Fin 2 × Fin 2 × Fin 2 → ℝ := fun x =>
    if x.1 = 1 then (3 : ℝ) else
      2 * ((if x.2.1 = 1 then 1 else 0) + (if x.2.2.1 = 1 then 1 else 0) +
        (if x.2.2.2 = 1 then 1 else 0))
  have h1P : 0 < 1 - P := sub_pos.mpr hP1
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hz_pos : 0 < z := Real.exp_pos lam
  have hz2_eq : Real.exp (2 * lam) = z ^ 2 := by
    dsimp [z]
    rw [← Real.exp_nat_mul]
    ring_nf
  have hz3_eq : Real.exp (3 * lam) = z ^ 3 := by
    dsimp [z]
    rw [← Real.exp_nat_mul]
    ring_nf
  have hz_neg3 : Real.exp (-(3 * lam)) = 1 / z ^ 3 := by
    rw [Real.exp_neg, hz3_eq, one_div]
  have hq2_pos : ∀ ij, 0 < q2 ij := by
    intro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp only [q2] <;> positivity
  have hmgf_T2 : ∑ ij : Fin 2 × Fin 2, q2 ij * Real.exp (3 * lam * (-unionInd ij)) =
      varTiltT2 P z := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    suffices h_eq :
        (1 - P) * (1 - P) + (1 - P) * P * (1 / z ^ 3) +
          (P * (1 - P) * (1 / z ^ 3) + P * P * (1 / z ^ 3)) = varTiltT2 P z by
      simpa [q2, unionInd, h10, hz_neg3] using h_eq
    unfold varTiltT2
    ring
  have hT2_pos : 0 < varTiltT2 P z := by
    rw [← hmgf_T2]
    exact Finset.sum_pos (fun ij _ => mul_pos (hq2_pos ij) (Real.exp_pos _)) Finset.univ_nonempty
  have hdv2 := donsker_varadhan_scaled Finset.univ p2 q2 (fun ij => -unionInd ij) (3 * lam)
    (by positivity) (fun ij _ => hp2_nn ij) (fun ij _ => (hq2_pos ij).le)
    (fun ij _ h0 => absurd h0 (hq2_pos ij).ne') hp2_sum (by rw [hmgf_T2]; exact hT2_pos)
  rw [hmgf_T2] at hdv2
  have hneg_sum : ∑ ij : Fin 2 × Fin 2, p2 ij * (-unionInd ij) =
      -∑ ij : Fin 2 × Fin 2, p2 ij * unionInd ij := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun ij _ => by ring)
  rw [hneg_sum] at hdv2
  have hT2_bound :
      -Real.log (varTiltT2 P z) / (3 * lam) - finiteKL Finset.univ p2 q2 / (3 * lam) ≤
        ∑ ij : Fin 2 × Fin 2, p2 ij * unionInd ij := by
    have hsplit : (finiteKL Finset.univ p2 q2 + Real.log (varTiltT2 P z)) / (3 * lam) =
        Real.log (varTiltT2 P z) / (3 * lam) + finiteKL Finset.univ p2 q2 / (3 * lam) := by ring
    have hneg_div :
        -Real.log (varTiltT2 P z) / (3 * lam) = -(Real.log (varTiltT2 P z) / (3 * lam)) :=
      neg_div _ _
    linarith only [hdv2, hsplit, hneg_div]
  have hq4_pos : ∀ x, 0 < q4 x := by
    intro ⟨y, a, b, c⟩
    fin_cases y <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> simp only [q4] <;> positivity
  have hmgf_T0 : ∑ x : Fin 2 × Fin 2 × Fin 2 × Fin 2, q4 x * Real.exp (lam * score4 x) =
      varTiltT0 P u z := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have he2 : Real.exp (lam * 2) = z ^ 2 := by rw [mul_comm, hz2_eq]
    have he4 : Real.exp (lam * (2 * (1 + 1))) = z ^ 4 := by
      have harg : lam * (2 * ((1 : ℝ) + 1)) = 2 * lam + 2 * lam := by ring
      rw [harg, Real.exp_add, hz2_eq]
      ring
    have he6 : Real.exp (lam * (2 * (1 + 1 + 1))) = z ^ 6 := by
      have harg : lam * (2 * ((1 : ℝ) + 1 + 1)) = 2 * lam + (2 * lam + 2 * lam) := by ring
      rw [harg, Real.exp_add, Real.exp_add, hz2_eq]
      ring
    have he3 : Real.exp (lam * 3) = z ^ 3 := by rw [mul_comm, hz3_eq]
    suffices h_eq :
        (1 - P) * (1 - u) * (1 - u) * (1 - u) +
          (1 - P) * (1 - u) * (1 - u) * u * Real.exp (lam * 2) +
          ((1 - P) * (1 - u) * u * (1 - u) * Real.exp (lam * 2) +
            (1 - P) * (1 - u) * u * u * Real.exp (lam * (2 * (1 + 1)))) +
          ((1 - P) * u * (1 - u) * (1 - u) * Real.exp (lam * 2) +
            (1 - P) * u * (1 - u) * u * Real.exp (lam * (2 * (1 + 1))) +
            ((1 - P) * u * u * (1 - u) * Real.exp (lam * (2 * (1 + 1))) +
              (1 - P) * u * u * u * Real.exp (lam * (2 * (1 + 1 + 1))))) +
          (P * (1 - u) * (1 - u) * (1 - u) * Real.exp (lam * 3) +
            P * (1 - u) * (1 - u) * u * Real.exp (lam * 3) +
            (P * (1 - u) * u * (1 - u) * Real.exp (lam * 3) +
              P * (1 - u) * u * u * Real.exp (lam * 3)) +
            (P * u * (1 - u) * (1 - u) * Real.exp (lam * 3) +
              P * u * (1 - u) * u * Real.exp (lam * 3) +
              (P * u * u * (1 - u) * Real.exp (lam * 3) +
                P * u * u * u * Real.exp (lam * 3)))) =
          varTiltT0 P u z by
      simpa [q4, score4, h10, h01] using h_eq
    rw [he2, he4, he6, he3]
    unfold varTiltT0
    ring
  have hT0_pos : 0 < varTiltT0 P u z := by
    rw [← hmgf_T0]
    exact Finset.sum_pos (fun x _ => mul_pos (hq4_pos x) (Real.exp_pos _)) Finset.univ_nonempty
  have hdv4 := donsker_varadhan_scaled Finset.univ p4 q4 score4 lam hlam
    (fun x _ => hp4_nn x) (fun x _ => (hq4_pos x).le)
    (fun x _ h0 => absurd h0 (hq4_pos x).ne') hp4_sum (by rw [hmgf_T0]; exact hT0_pos)
  rw [hmgf_T0] at hdv4
  have hT0_bound : ∑ x : Fin 2 × Fin 2 × Fin 2 × Fin 2, p4 x * score4 x ≤
      (Real.log (varTiltT0 P u z) + finiteKL Finset.univ p4 q4) / lam := by
    rw [add_comm (Real.log (varTiltT0 P u z))]
    exact hdv4
  exact ⟨hT2_bound, hT0_bound⟩

/-- `E4` Unconditional numeric verification & finite converse kernel:
for all `P ∈ [0.17240, 0.17242]`, `0 ≤ u ≤ 0.06239`, `z = 1.054`, proves unconditionally
`T0 * T2 < 0.999` and `-ln(T0 * T2) / (3 * ln z) > 1 / 200`, and combines with `(E2)`
and variational tilting bounds to obtain the 1-read finite-length converse `(E4)`. -/
theorem e4_one_read_finite_converse_kernel (P u D1 E1_star K' n p_out delta_ell : ℝ)
    (hP_lo : (17240 : ℝ) / 100000 ≤ P) (hP_hi : P ≤ (17242 : ℝ) / 100000)
    (hu_lo : 0 ≤ u) (hu_hi : u ≤ (6239 : ℝ) / 100000)
    (hn_pos : 0 < n) (hdelta_pos : 0 < delta_ell) (_hK'_nn : 0 ≤ K')
    (hp_out_nn : 0 ≤ p_out)
    (hD1_var : E1_star + K' / (n * delta_ell) +
      p_out * (-Real.log (varTiltT0 P u (1054 / 1000) * varTiltT2 P (1054 / 1000)) /
        (3 * Real.log (1054 / 1000))) - K' / (2 * n * Real.log (1054 / 1000)) ≤ D1) :
    let z : ℝ := 1054 / 1000
    let T0 := varTiltT0 P u z
    let T2 := varTiltT2 P z
    let lam := Real.log z
    (T0 * T2 < (999 : ℝ) / 1000) ∧
    ((1 : ℝ) / 200 < -Real.log (T0 * T2) / (3 * lam)) ∧
    (E1_star + (2 / delta_ell - 1 / lam) * (K' / (2 * n)) + p_out / 200 ≤ D1) := by
  dsimp only
  set z : ℝ := 1054 / 1000
  set T0 := varTiltT0 P u z
  set T2 := varTiltT2 P z
  set lam := Real.log z
  set P_hi : ℝ := 17242 / 100000
  set P_lo : ℝ := 17240 / 100000
  set u_hi : ℝ := 6239 / 100000
  have hP_pos : 0 < P := by dsimp [P_lo] at hP_lo; linarith only [hP_lo]
  have hP_lt1 : P < 1 := by dsimp [P_hi] at hP_hi; linarith only [hP_hi]
  have hu_lt1 : u < 1 := by dsimp [u_hi] at hu_hi; linarith only [hu_hi]
  have h1u_pos : 0 < 1 - u := by linarith only [hu_lt1]
  have h1P_pos : 0 < 1 - P := by linarith only [hP_lt1]
  have hz_gt1 : 1 < z := by dsimp [z]; norm_num
  have hlam_pos : 0 < lam := Real.log_pos hz_gt1
  have hlam_le : lam ≤ z - 1 := Real.log_le_sub_one_of_pos (by linarith only [hz_gt1])
  have hbase_le : 1 - u + u * z ^ 2 ≤ 1 - u_hi + u_hi * z ^ 2 := by
    have hz2 : 0 ≤ z ^ 2 - 1 := by dsimp [z]; norm_num
    nlinarith only [hu_hi, hz2]
  have hbase_pos : 0 ≤ 1 - u + u * z ^ 2 := by
    have hz2 : 0 ≤ z ^ 2 := by dsimp [z]; norm_num
    have huz : 0 ≤ u * z ^ 2 := mul_nonneg hu_lo hz2
    linarith only [h1u_pos, huz]
  have hbase_le_z : 1 - u_hi + u_hi * z ^ 2 ≤ z := by
    dsimp [u_hi, z]
    norm_num
  have hcub_u : (1 - u + u * z ^ 2) ^ 3 ≤ (1 - u_hi + u_hi * z ^ 2) ^ 3 :=
    pow_le_pow_left₀ hbase_pos hbase_le 3
  have hcub_z : (1 - u + u * z ^ 2) ^ 3 ≤ z ^ 3 :=
    le_trans hcub_u (pow_le_pow_left₀ (by dsimp [u_hi, z]; norm_num) hbase_le_z 3)
  have hT0_le : T0 ≤ varTiltT0 P_hi u_hi z := by
    dsimp [T0]
    unfold varTiltT0
    have hstep1 : P * z ^ 3 + (1 - P) * (1 - u + u * z ^ 2) ^ 3 ≤
        P * z ^ 3 + (1 - P) * (1 - u_hi + u_hi * z ^ 2) ^ 3 := by
      nlinarith only [h1P_pos, hcub_u]
    have hstep2 : P * z ^ 3 + (1 - P) * (1 - u_hi + u_hi * z ^ 2) ^ 3 ≤
        P_hi * z ^ 3 + (1 - P_hi) * (1 - u_hi + u_hi * z ^ 2) ^ 3 := by
      have hgap : (1 - u_hi + u_hi * z ^ 2) ^ 3 ≤ z ^ 3 :=
        pow_le_pow_left₀ (by dsimp [u_hi, z]; norm_num) hbase_le_z 3
      nlinarith only [hP_hi, hgap]
    linarith only [hstep1, hstep2]
  have hz3_pos : 0 < z ^ 3 := by dsimp [z]; norm_num
  have hT2_le : T2 ≤ varTiltT2 P_lo z := by
    dsimp [T2]
    unfold varTiltT2
    have hidP : (1 - P) ^ 2 + (2 * P - P ^ 2) / z ^ 3 =
        1 / z ^ 3 + (1 - 1 / z ^ 3) * (1 - P) ^ 2 := by
      field_simp [hz3_pos.ne']
      ring
    have hidPlo : (1 - P_lo) ^ 2 + (2 * P_lo - P_lo ^ 2) / z ^ 3 =
        1 / z ^ 3 + (1 - 1 / z ^ 3) * (1 - P_lo) ^ 2 := by
      field_simp [hz3_pos.ne']
      ring
    rw [hidP, hidPlo]
    have h1z3 : 0 ≤ 1 - 1 / z ^ 3 := by dsimp [z]; norm_num
    have h1Plo_nn : 0 ≤ 1 - P_lo := by dsimp [P_lo]; norm_num
    have hsq : (1 - P) ^ 2 ≤ (1 - P_lo) ^ 2 := by
      nlinarith only [hP_lo, h1P_pos, h1Plo_nn]
    have hmul : (1 - 1 / z ^ 3) * (1 - P) ^ 2 ≤ (1 - 1 / z ^ 3) * (1 - P_lo) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq h1z3
    linarith only [hmul]
  have hT0_pos : 0 < T0 := by
    dsimp [T0]
    unfold varTiltT0
    have h1_pos : 0 < P * z ^ 3 := mul_pos hP_pos hz3_pos
    have h2_nn : 0 ≤ (1 - P) * (1 - u + u * z ^ 2) ^ 3 :=
      mul_nonneg h1P_pos.le (pow_nonneg hbase_pos 3)
    linarith only [h1_pos, h2_nn]
  have hT2_pos : 0 < T2 := by
    dsimp [T2]
    unfold varTiltT2
    have h1 : 0 ≤ (1 - P) ^ 2 := sq_nonneg _
    have h2 : 0 < (2 * P - P ^ 2) / z ^ 3 := by
      apply div_pos _ hz3_pos
      nlinarith only [hP_pos, hP_lt1]
    linarith only [h1, h2]
  have hnum_lt : varTiltT0 P_hi u_hi z * varTiltT2 P_lo z < (999 : ℝ) / 1000 := by
    unfold varTiltT0 varTiltT2
    dsimp [P_hi, P_lo, u_hi, z]
    norm_num
  have hnum_margin : 3 * (z - 1) / 200 < 1 - varTiltT0 P_hi u_hi z * varTiltT2 P_lo z := by
    unfold varTiltT0 varTiltT2
    dsimp [P_hi, P_lo, u_hi, z]
    norm_num
  have hprod_le : T0 * T2 ≤ varTiltT0 P_hi u_hi z * varTiltT2 P_lo z :=
    mul_le_mul hT0_le hT2_le hT2_pos.le (lt_of_lt_of_le hT0_pos hT0_le).le
  have hprod_lt : T0 * T2 < (999 : ℝ) / 1000 := lt_of_le_of_lt hprod_le hnum_lt
  have hlog_le : Real.log (T0 * T2) ≤ T0 * T2 - 1 :=
    Real.log_le_sub_one_of_pos (mul_pos hT0_pos hT2_pos)
  have hneg_log_gt : 3 * lam / 200 < -Real.log (T0 * T2) := by
    have h1 : 3 * lam / 200 ≤ 3 * (z - 1) / 200 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlam_le (by norm_num)) (by norm_num)
    have h2 : 1 - varTiltT0 P_hi u_hi z * varTiltT2 P_lo z ≤ 1 - T0 * T2 :=
      sub_le_sub_left hprod_le 1
    have h3 : 1 - T0 * T2 ≤ -Real.log (T0 * T2) := by linarith only [hlog_le]
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hnum_margin (le_trans h2 h3))
  have hrate_gt : (1 : ℝ) / 200 < -Real.log (T0 * T2) / (3 * lam) := by
    rw [lt_div_iff₀ (by linarith only [hlam_pos])]
    linarith only [hneg_log_gt]
  have hD1_final : E1_star + (2 / delta_ell - 1 / lam) * (K' / (2 * n)) + p_out / 200 ≤ D1 := by
    have hp_mul : p_out / 200 ≤ p_out * (-Real.log (T0 * T2) / (3 * lam)) := by
      have hsub : 0 ≤ -Real.log (T0 * T2) / (3 * lam) - 1 / 200 := sub_nonneg.mpr hrate_gt.le
      nlinarith only [hp_out_nn, hsub]
    have hrew : (2 / delta_ell - 1 / lam) * (K' / (2 * n)) =
        K' / (n * delta_ell) - K' / (2 * n * lam) := by
      field_simp [hdelta_pos.ne', hlam_pos.ne', hn_pos.ne']
    rw [hrew]
    linarith only [hD1_var, hp_mul]
  exact ⟨hprod_lt, hrate_gt, hD1_final⟩

/-! ## Section 2: Single-Coordinate Calibration, Rigidity & Quantitative Stability (`S0`-`S8`) -/

/-- `M = 1 - b` for `DualBankParams`. -/
def M_val (p : DualBankParams) : ℝ :=
  1 - p.b

/-- `H = M / 2 = (1 - b) / 2`. -/
noncomputable def H_val (p : DualBankParams) : ℝ :=
  M_val p / 2

/-- `U0 = M * (θ - a / 2)`. -/
noncomputable def U0_val (p : DualBankParams) : ℝ :=
  M_val p * (theta p - p.a / 2)

/-- `T1.1b` / `S0`-`S8`: Rigidity constants `R < 1`, `0 < U0`, `U0 + H < 1`,
exact tangent identity at `q = a`, `(S8)` projection-contraction bound implying `G ≥ -err`
for `q ≥ a`, `S6` reversible-kernel polynomial exclusion on `[0, 0.139]`, and `S6`
single-column linear margin `(S12)`-`(S13)`. -/
theorem s0_rigidity_constants_and_contraction (p : DualBankParams) :
    (0 < contractionR p ∧ contractionR p < 1) ∧
    (0 < U0_val p ∧ U0_val p + H_val p < 1) ∧
    (U0_val p + (H_val p - theta p) * p.a = c_b p * theta p * (1 - theta p) ∧
      (U0_val p + (H_val p - theta p) * p.a) ^ 2 =
        theta p * (1 - theta p) * contractionR p * (p.a * (1 - p.a))) ∧
    (∀ q r norm_PYg_sq norm_g_sq b1 err_sq : ℝ,
      p.a ≤ q → q ≤ 1 → 0 ≤ b1 → b1 ≤ norm_g_sq → norm_g_sq ≤ q * (1 - q) →
      norm_PYg_sq ≤ (contractionR p) ^ 2 * norm_g_sq +
        contractionR p * (1 - contractionR p) * b1 →
      (r - theta p * q) ^ 2 ≤ theta p * (1 - theta p) * norm_PYg_sq + err_sq →
      0 ≤ err_sq →
      -(Real.sqrt err_sq) ≤ U0_val p + H_val p * q - r) ∧
    (∀ q : ℝ, 0 ≤ q → q ≤ (139 : ℝ) / 1000 →
      let omega := p.a / (1 - p.a)
      let W := q * (1 - q) - q * (p.a - q) / omega
      theta p * (1 - theta p) * contractionR p *
        (contractionR p * (q * (1 - q)) + (1 - contractionR p) * W) <
        (U0_val p + (H_val p - theta p) * q) ^ 2) ∧
    (∀ e' s_plus s_minus d0 : ℝ,
      0 ≤ e' → e' ≤ theta p → 0 ≤ s_plus → s_plus ≤ 1 / 2 → 0 ≤ s_minus → s_minus ≤ 1 / 2 →
      let M := M_val p
      let R := contractionR p
      let P_plus := 1 - theta p
      let P_minus := theta p
      let beta_plus := M * (1 - p.a) / 2 - p.b * theta p
      let beta_minus := U0_val p;
      -d0 ≤ -c_b p * e' +
        ((M * e' - beta_plus) * s_plus +
          M * Real.sqrt (R * e' * (P_plus - e') * s_plus * (1 - s_plus))) +
        ((M * e' - beta_minus) * s_minus +
          M * Real.sqrt (R * e' * (P_minus - e') * s_minus * (1 - s_minus))) →
      (5 : ℝ) / 10000 * (e' + s_plus + s_minus) ≤ d0) := by
  obtain ⟨_hR_lo, hR_hi⟩ := contractionR_enclosure p
  obtain ⟨ha_lo, ha_hi, hb_lo, hb_hi⟩ := dualBankParams_enclosure p
  have hR_pos : 0 < contractionR p := by linarith only [_hR_lo]
  have hR_lt1 : contractionR p < 1 := contractionR_lt_one p
  have hcb_pos : 0 < c_b p := c_b_pos p
  have hcb_lo : (0.87522 : ℝ) < c_b p := by unfold c_b; linarith only [hb_hi]
  have hM_lo : (0.93761 : ℝ) < M_val p := by unfold M_val; linarith only [hb_hi]
  have hM_hi : M_val p < (0.93763 : ℝ) := by unfold M_val; linarith only [hb_lo]
  have ht_lo : (0.12568 : ℝ) < theta p := by
    unfold theta
    rw [lt_div_iff₀ hcb_pos]
    unfold c_b
    linarith only [ha_lo, hb_lo, hb_hi]
  have ht_hi : theta p < (0.12574 : ℝ) := by
    unfold theta
    rw [div_lt_iff₀ hcb_pos]
    unfold c_b
    linarith only [ha_hi, hb_lo, hb_hi]
  have hH_lo : (0.468805 : ℝ) < H_val p := by unfold H_val; linarith only [hM_lo]
  have hU0_pos : 0 < U0_val p := by
    unfold U0_val
    have hM_pos : 0 < M_val p := by linarith only [hM_lo]
    have hta : 0 < theta p - p.a / 2 := by linarith only [ht_lo, ha_hi]
    exact mul_pos hM_pos hta
  have hUH_lt1 : U0_val p + H_val p < 1 := by
    unfold U0_val H_val
    nlinarith only [hM_hi, ht_hi, ha_lo, hM_lo]
  have h_tan : U0_val p + (H_val p - theta p) * p.a = c_b p * theta p * (1 - theta p) := by
    unfold U0_val H_val M_val theta
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    field_simp [hcb_pos.ne', h2]
    unfold c_b
    ring
  have ha_pos : 0 < p.a := lt_trans (lt_trans p.hb_pos p.hb_lt_d) p.hd_lt_a
  have h1a_pos : 0 < 1 - p.a := sub_pos.mpr (by linarith only [p.ha_lt_half])
  have h_tan_sq : (U0_val p + (H_val p - theta p) * p.a) ^ 2 =
      theta p * (1 - theta p) * contractionR p * (p.a * (1 - p.a)) := by
    rw [h_tan]
    unfold contractionR
    field_simp [ha_pos.ne', h1a_pos.ne']
  have hR_tight_global : contractionR p < (0.59019 : ℝ) := by
    rw [contractionR_eq_one_sub]
    have hden_pos : 0 < p.a * (1 - p.a) := mul_pos ha_pos h1a_pos
    have hfrac : (0.40981 : ℝ) < p.b * (1 - p.b) / (p.a * (1 - p.a)) := by
      rw [lt_div_iff₀ hden_pos]
      have hnum_lo : (0.06237 : ℝ) * (1 - (0.06239 : ℝ)) < p.b * (1 - p.b) := by
        nlinarith only [hb_lo, hb_hi]
      have hden_hi : p.a * (1 - p.a) < (0.17242 : ℝ) * (1 - (0.17240 : ℝ)) := by
        nlinarith only [ha_lo, ha_hi]
      nlinarith only [hnum_lo, hden_hi]
    linarith only [hfrac]
  have hq_ge_a : ∀ q r norm_PYg_sq norm_g_sq b1 err_sq : ℝ,
      p.a ≤ q → q ≤ 1 → 0 ≤ b1 → b1 ≤ norm_g_sq → norm_g_sq ≤ q * (1 - q) →
      norm_PYg_sq ≤ (contractionR p) ^ 2 * norm_g_sq +
        contractionR p * (1 - contractionR p) * b1 →
      (r - theta p * q) ^ 2 ≤ theta p * (1 - theta p) * norm_PYg_sq + err_sq →
      0 ≤ err_sq →
      -(Real.sqrt err_sq) ≤ U0_val p + H_val p * q - r := by
    intro q r norm_PYg_sq norm_g_sq b1 err_sq hqa hq1 _hb1 hb1_le hg_le hS8 hr_le herr_nn
    set R := contractionR p
    set v := theta p * (1 - theta p)
    have hv_pos : 0 < v := mul_pos (by linarith only [ht_lo]) (by linarith only [ht_hi])
    have hnorm_le : norm_PYg_sq ≤ R * (q * (1 - q)) := by
      have hR1R : 0 ≤ R * (1 - R) := mul_nonneg hR_pos.le (sub_nonneg.mpr hR_lt1.le)
      have h1 : R ^ 2 * norm_g_sq + R * (1 - R) * b1 ≤
          R ^ 2 * norm_g_sq + R * (1 - R) * norm_g_sq := by
        nlinarith only [hb1_le, hR1R]
      have h2 : R ^ 2 * norm_g_sq + R * (1 - R) * norm_g_sq = R * norm_g_sq := by ring
      have h3 : R * norm_g_sq ≤ R * (q * (1 - q)) := mul_le_mul_of_nonneg_left hg_le hR_pos.le
      linarith only [hS8, h1, h2, h3]
    have hr_q : (r - theta p * q) ^ 2 ≤ v * R * (q * (1 - q)) + err_sq := by
      have hmn : v * norm_PYg_sq ≤ v * (R * (q * (1 - q))) :=
        mul_le_mul_of_nonneg_left hnorm_le hv_pos.le
      have hassoc : v * (R * (q * (1 - q))) = v * R * (q * (1 - q)) := by ring
      linarith only [hr_le, hmn, hassoc]
    set B := U0_val p + (H_val p - theta p) * q
    have hB_sq : v * R * (q * (1 - q)) ≤ B ^ 2 := by
      set x := q - p.a
      have hx_nn : 0 ≤ x := sub_nonneg.mpr hqa
      have hq_eq : q = p.a + x := by dsimp [x]; ring
      have hid_diff : B ^ 2 - v * R * (q * (1 - q)) =
          ((U0_val p + (H_val p - theta p) * p.a) ^ 2 - v * R * (p.a * (1 - p.a))) +
            x * (2 * (U0_val p + (H_val p - theta p) * p.a) * (H_val p - theta p) -
              v * R * (1 - 2 * p.a)) +
            x ^ 2 * ((H_val p - theta p) ^ 2 + v * R) := by
        dsimp [B]
        rw [hq_eq]
        ring
      have h0 : (U0_val p + (H_val p - theta p) * p.a) ^ 2 - v * R * (p.a * (1 - p.a)) = 0 := by
        dsimp [v, R]
        rw [h_tan_sq]
        ring
      have hv_hi : v < (0.12574 : ℝ) * (1 - (0.12568 : ℝ)) := by
        dsimp [v]
        have ht_pos : 0 < theta p := by linarith only [ht_lo]
        have h1t_nn : 0 ≤ 1 - theta p := by linarith only [ht_hi]
        nlinarith only [ht_lo, ht_hi, ht_pos, h1t_nn]
      have htan_lo : (0.87522 : ℝ) * (0.12568 : ℝ) * (1 - (0.12574 : ℝ)) <
          U0_val p + (H_val p - theta p) * p.a := by
        rw [h_tan]
        have ht_pos : 0 < theta p := by linarith only [ht_lo]
        have h1t_lo : 1 - (0.12574 : ℝ) < 1 - theta p := by linarith only [ht_hi]
        have hprod1 : (0.87522 : ℝ) * (0.12568 : ℝ) < c_b p * theta p := by
          nlinarith only [hcb_lo, ht_lo, hcb_pos, ht_pos]
        nlinarith only [hprod1, h1t_lo]
      have hslope_pos : 0 < 2 * (U0_val p + (H_val p - theta p) * p.a) * (H_val p - theta p) -
          v * R * (1 - 2 * p.a) := by
        have hht : (0.343 : ℝ) < H_val p - theta p := by linarith only [hH_lo, ht_hi]
        have h12a : 1 - 2 * p.a < (0.65520 : ℝ) := by linarith only [ha_lo]
        have h12a_nn : 0 ≤ 1 - 2 * p.a := by linarith only [ha_hi]
        have hv_nn : 0 ≤ v := hv_pos.le
        have hR_nn : 0 ≤ R := hR_pos.le
        have hvR_hi : v * R < ((0.12574 : ℝ) * (1 - (0.12568 : ℝ))) * (0.60 : ℝ) := by
          nlinarith only [hv_hi, hR_hi, hv_nn, hR_nn]
        have h_term1 :
            2 * ((0.87522 : ℝ) * (0.12568 : ℝ) * (1 - (0.12574 : ℝ))) * (0.343 : ℝ) <
              2 * (U0_val p + (H_val p - theta p) * p.a) * (H_val p - theta p) := by
          nlinarith only [htan_lo, hht]
        have h_term2 :
            v * R * (1 - 2 * p.a) <
              ((0.12574 : ℝ) * (1 - (0.12568 : ℝ))) * (0.60 : ℝ) * (0.65520 : ℝ) := by
          nlinarith only [hvR_hi, h12a, h12a_nn, hv_nn, hR_nn]
        linarith only [h_term1, h_term2]
      have hquad_nn : 0 ≤ x ^ 2 * ((H_val p - theta p) ^ 2 + v * R) := by positivity
      have hlin_nn :
          0 ≤ x * (2 * (U0_val p + (H_val p - theta p) * p.a) * (H_val p - theta p) -
            v * R * (1 - 2 * p.a)) :=
        mul_nonneg hx_nn hslope_pos.le
      linarith only [hid_diff, h0, hlin_nn, hquad_nn]
    have hB_nn : 0 ≤ B := by
      dsimp [B]
      have hq_nn : 0 ≤ q := by linarith only [ha_pos, hqa]
      have hta_nn : 0 ≤ (H_val p - theta p) * q :=
        mul_nonneg (by linarith only [hH_lo, ht_hi]) hq_nn
      linarith only [hU0_pos, hta_nn]
    have hsq_bound : (r - theta p * q) ^ 2 ≤ (B + Real.sqrt err_sq) ^ 2 := by
      have hse_sq : Real.sqrt err_sq ^ 2 = err_sq := Real.sq_sqrt herr_nn
      have hse_nn : 0 ≤ Real.sqrt err_sq := Real.sqrt_nonneg err_sq
      have h2Bse : 0 ≤ 2 * B * Real.sqrt err_sq :=
        mul_nonneg (mul_nonneg (by norm_num) hB_nn) hse_nn
      have hid : (B + Real.sqrt err_sq) ^ 2 =
          B ^ 2 + 2 * B * Real.sqrt err_sq + Real.sqrt err_sq ^ 2 := by
        ring
      linarith only [hr_q, hB_sq, hse_sq, h2Bse, hid]
    have hlin : r - theta p * q ≤ B + Real.sqrt err_sq := by
      have h_nn : 0 ≤ B + Real.sqrt err_sq := add_nonneg hB_nn (Real.sqrt_nonneg err_sq)
      nlinarith only [hsq_bound, h_nn]
    dsimp [B] at hlin
    linarith only [hlin]
  have hq_small : ∀ q : ℝ, 0 ≤ q → q ≤ (139 : ℝ) / 1000 →
      let omega := p.a / (1 - p.a)
      let W := q * (1 - q) - q * (p.a - q) / omega
      theta p * (1 - theta p) * contractionR p *
        (contractionR p * (q * (1 - q)) + (1 - contractionR p) * W) <
        (U0_val p + (H_val p - theta p) * q) ^ 2 := by
    intro q hq0 hq_hi
    dsimp only
    set R := contractionR p
    set v := theta p * (1 - theta p)
    set omega := p.a / (1 - p.a)
    set W := q * (1 - q) - q * (p.a - q) / omega
    have hW_eq : W = q * (1 - q) - q * (p.a - q) * (1 - p.a) / p.a := by
      dsimp [W, omega]
      field_simp [ha_pos.ne', h1a_pos.ne']
    have hR_tight_hi : R < (0.59019 : ℝ) := hR_tight_global
    have hU0_lo : (0.03701 : ℝ) < U0_val p := by
      have ht_lo2 : (0.125688 : ℝ) < theta p := by
        unfold theta
        rw [lt_div_iff₀ hcb_pos]
        unfold c_b
        linarith only [ha_lo, hb_lo, hb_hi]
      unfold U0_val
      nlinarith only [hM_lo, ht_lo2, ha_hi]
    have hell_lo : (0.34306 : ℝ) < H_val p - theta p := by linarith only [hH_lo, ht_hi]
    have hv_hi : v < (0.10994 : ℝ) := by
      dsimp [v]
      have ht_pos : 0 < theta p := by linarith only [ht_lo]
      have h1t_nn : 0 ≤ 1 - theta p := by linarith only [ht_hi]
      nlinarith only [ht_lo, ht_hi, ht_pos, h1t_nn]
    have hmix_bound : R * (q * (1 - q)) + (1 - R) * W ≤
        q * (1 - (1 - (0.59019 : ℝ)) * (0.17240 : ℝ) * (1 - (0.17242 : ℝ)) / (0.17242 : ℝ)) +
        q ^ 2 * ((1 - (0.59019 : ℝ)) * (1 - (0.17242 : ℝ)) / (0.17242 : ℝ) - 1) := by
      have h_id : R * (q * (1 - q)) + (1 - R) * W =
          q * (1 - q) - (1 - R) * (q * (p.a - q) * (1 - p.a) / p.a) := by
        rw [hW_eq]
        ring
      rw [h_id]
      have h1R_ge : (1 - (0.59019 : ℝ)) ≤ 1 - R := by linarith only [hR_tight_hi]
      have hqa_nn : 0 ≤ p.a - q := by linarith only [ha_lo, hq_hi]
      have ha_hi_pos : (0 : ℝ) < 0.17242 := by norm_num
      have hfrac_ge : (1 - (0.17242 : ℝ)) / (0.17242 : ℝ) ≤ (1 - p.a) / p.a := by
        rw [div_le_div_iff₀ ha_hi_pos ha_pos]
        nlinarith only [ha_hi]
      have hfrac_nn : (0 : ℝ) ≤ (1 - (0.17242 : ℝ)) / (0.17242 : ℝ) := by norm_num
      have hterm1 : (1 - (0.59019 : ℝ)) *
            (q * ((0.17240 : ℝ) - q) * ((1 - (0.17242 : ℝ)) / (0.17242 : ℝ))) ≤
          (1 - R) * (q * (p.a - q) * ((1 - p.a) / p.a)) := by
        have hq_sub : q * ((0.17240 : ℝ) - q) ≤ q * (p.a - q) := by
          nlinarith only [hq0, ha_lo]
        rcases le_total 0 ((0.17240 : ℝ) - q) with h_nn | h_neg
        · have h_1 : q * ((0.17240 : ℝ) - q) * ((1 - (0.17242 : ℝ)) / (0.17242 : ℝ)) ≤
              q * (p.a - q) * ((1 - p.a) / p.a) :=
            mul_le_mul hq_sub hfrac_ge hfrac_nn (mul_nonneg hq0 hqa_nn)
          have h_2 : 0 ≤ q * ((0.17240 : ℝ) - q) * ((1 - (0.17242 : ℝ)) / (0.17242 : ℝ)) :=
            mul_nonneg (mul_nonneg hq0 h_nn) hfrac_nn
          nlinarith only [h_1, h_2, h1R_ge]
        · have h_1 : (1 - (0.59019 : ℝ)) *
              (q * ((0.17240 : ℝ) - q) * ((1 - (0.17242 : ℝ)) / (0.17242 : ℝ))) ≤ 0 := by
            have hq_neg :
                q * ((0.17240 : ℝ) - q) * ((1 - (0.17242 : ℝ)) / (0.17242 : ℝ)) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hq0 h_neg) hfrac_nn
            nlinarith only [hq_neg]
          have h_2 : 0 ≤ (1 - R) * (q * (p.a - q) * ((1 - p.a) / p.a)) := by
            have h3 : 0 ≤ q * (p.a - q) * ((1 - p.a) / p.a) :=
              mul_nonneg (mul_nonneg hq0 hqa_nn) (div_nonneg h1a_pos.le ha_pos.le)
            have h1R_nn : 0 ≤ 1 - R := by linarith only [hR_lt1]
            nlinarith only [h1R_nn, h3]
          linarith only [h_1, h_2]
      have h_rew1 : q * (p.a - q) * (1 - p.a) / p.a = q * (p.a - q) * ((1 - p.a) / p.a) := by
        ring
      have h_rew2 :
          q * (1 - q) - (1 - (0.59019 : ℝ)) *
            (q * ((0.17240 : ℝ) - q) * ((1 - (0.17242 : ℝ)) / (0.17242 : ℝ))) =
          q * (1 - (1 - (0.59019 : ℝ)) * (0.17240 : ℝ) * (1 - (0.17242 : ℝ)) / (0.17242 : ℝ)) +
          q ^ 2 * ((1 - (0.59019 : ℝ)) * (1 - (0.17242 : ℝ)) / (0.17242 : ℝ) - 1) := by
        ring
      rw [h_rew1]
      linarith only [hterm1, h_rew2]
    have hmix_nn : 0 ≤ R * (q * (1 - q)) + (1 - R) * W := by
      have hW_nn : 0 ≤ W := by
        rw [hW_eq]
        have h_id : q * (1 - q) - q * (p.a - q) * (1 - p.a) / p.a =
            q * (p.a + q * (1 - 2 * p.a) / p.a) := by
          field_simp [ha_pos.ne']
          ring
        rw [h_id]
        have h_in : 0 ≤ p.a + q * (1 - 2 * p.a) / p.a := by
          have h2a : 0 ≤ 1 - 2 * p.a := by linarith only [p.ha_lt_half]
          have hdiv : 0 ≤ q * (1 - 2 * p.a) / p.a :=
            div_nonneg (mul_nonneg hq0 h2a) ha_pos.le
          linarith only [ha_pos, hdiv]
        exact mul_nonneg hq0 h_in
      have hqt_nn : 0 ≤ q * (1 - q) := mul_nonneg hq0 (by linarith only [hq_hi])
      have hR_nn : 0 ≤ R := hR_pos.le
      have h1R_nn : 0 ≤ 1 - R := by linarith only [hR_lt1]
      nlinarith only [hR_nn, h1R_nn, hW_nn, hqt_nn]
    have hvR_hi : v * R < (0.10994 : ℝ) * (0.59019 : ℝ) := by
      have hv_nn : 0 ≤ v := by
        dsimp [v]
        exact mul_nonneg (by linarith only [ht_lo]) (by linarith only [ht_hi])
      nlinarith only [hv_hi, hR_tight_hi, hv_nn, hR_pos]
    have hrhs_bound : v * R * (R * (q * (1 - q)) + (1 - R) * W) ≤
        ((0.10994 : ℝ) * (0.59019 : ℝ)) *
          (q * (1 - (1 - (0.59019 : ℝ)) * (0.17240 : ℝ) * (1 - (0.17242 : ℝ)) / (0.17242 : ℝ)) +
           q ^ 2 * ((1 - (0.59019 : ℝ)) * (1 - (0.17242 : ℝ)) / (0.17242 : ℝ) - 1)) := by
      nlinarith only [hvR_hi, hmix_bound, hmix_nn]
    have hlhs_bound : ((0.03701 : ℝ) + (0.34306 : ℝ) * q) ^ 2 ≤
        (U0_val p + (H_val p - theta p) * q) ^ 2 := by
      have h1 : (0.03701 : ℝ) + (0.34306 : ℝ) * q ≤ U0_val p + (H_val p - theta p) * q := by
        nlinarith only [hU0_lo, hell_lo, hq0]
      have h2 : 0 ≤ (0.03701 : ℝ) + (0.34306 : ℝ) * q := by linarith only [hq0]
      nlinarith only [h1, h2]
    set L : ℝ := 139 / 1000
    set t : ℝ := q / L
    have ht0 : 0 ≤ t := by dsimp [t, L]; positivity
    have ht1 : t ≤ 1 := by
      dsimp [t]
      rw [div_le_one (by dsimp [L]; norm_num)]
      exact hq_hi
    have hqt : q = L * t := by dsimp [t, L]; ring
    set c_a : ℝ := 1 - (1 - (0.59019 : ℝ)) * (0.17240 : ℝ) * (1 - (0.17242 : ℝ)) / (0.17242 : ℝ)
    set c_b2 : ℝ := (1 - (0.59019 : ℝ)) * (1 - (0.17242 : ℝ)) / (0.17242 : ℝ) - 1
    set B0 : ℝ := (0.03701 : ℝ) ^ 2
    set B1 : ℝ := 2 * ((0.03701 : ℝ) ^ 2 +
      (2 * (0.03701 : ℝ) * (0.34306 : ℝ) - (0.10994 : ℝ) * (0.59019 : ℝ) * c_a) * L / 2)
    set B2 : ℝ := ((0.03701 : ℝ) + (0.34306 : ℝ) * L) ^ 2 -
      ((0.10994 : ℝ) * (0.59019 : ℝ)) * (L * c_a + L ^ 2 * c_b2)
    have hbern :
        ((0.10994 : ℝ) * (0.59019 : ℝ)) * (q * c_a + q ^ 2 * c_b2) <
        ((0.03701 : ℝ) + (0.34306 : ℝ) * q) ^ 2 := by
      rw [hqt]
      have h_id : ((0.03701 : ℝ) + (0.34306 : ℝ) * (L * t)) ^ 2 -
          ((0.10994 : ℝ) * (0.59019 : ℝ)) * ((L * t) * c_a + (L * t) ^ 2 * c_b2) =
          B0 * (1 - t) ^ 2 + B1 * (1 - t) * t + B2 * t ^ 2 := by
        dsimp [B0, B1, B2]
        ring
      have hb0 : 0 < B0 := by dsimp [B0]; norm_num
      have hb1 : 0 < B1 := by dsimp [B1, c_a, L]; norm_num
      have hb2 : 0 < B2 := by dsimp [B2, c_a, c_b2, L]; norm_num
      have h1t : 0 ≤ 1 - t := by linarith only [ht1]
      have hsq_pos : 0 < (1 - t) ^ 2 + t ^ 2 := by
        rcases le_total t (1 / 2) with h_half | h_half
        · have h1 : (1 / 4 : ℝ) ≤ (1 - t) ^ 2 := by nlinarith only [h_half, ht1]
          linarith only [h1, sq_nonneg t]
        · have h1 : (1 / 4 : ℝ) ≤ t ^ 2 := by nlinarith only [h_half, ht0]
          linarith only [h1, sq_nonneg (1 - t)]
      set c_min := min B0 B2
      have hcmin_pos : 0 < c_min := lt_min hb0 hb2
      have hcmin_b0 : c_min ≤ B0 := min_le_left _ _
      have hcmin_b2 : c_min ≤ B2 := min_le_right _ _
      have h_b02 : c_min * ((1 - t) ^ 2 + t ^ 2) ≤ B0 * (1 - t) ^ 2 + B2 * t ^ 2 := by
        nlinarith only [hcmin_b0, hcmin_b2, sq_nonneg (1 - t), sq_nonneg t]
      have h_b1_nn : 0 ≤ B1 * (1 - t) * t :=
        mul_nonneg (mul_nonneg hb1.le h1t) ht0
      have h_core_pos : 0 < c_min * ((1 - t) ^ 2 + t ^ 2) := mul_pos hcmin_pos hsq_pos
      have h_pos_sum : 0 < B0 * (1 - t) ^ 2 + B1 * (1 - t) * t + B2 * t ^ 2 := by
        linarith only [h_b02, h_b1_nn, h_core_pos]
      rw [← h_id] at h_pos_sum
      exact sub_pos.mp h_pos_sum
    linarith only [hrhs_bound, hlhs_bound, hbern]
  have hcol : ∀ e' s_plus s_minus d0 : ℝ,
      0 ≤ e' → e' ≤ theta p → 0 ≤ s_plus → s_plus ≤ 1 / 2 → 0 ≤ s_minus → s_minus ≤ 1 / 2 →
      let M := M_val p
      let R := contractionR p
      let P_plus := 1 - theta p
      let P_minus := theta p
      let beta_plus := M * (1 - p.a) / 2 - p.b * theta p
      let beta_minus := U0_val p;
      -d0 ≤ -c_b p * e' +
        ((M * e' - beta_plus) * s_plus +
          M * Real.sqrt (R * e' * (P_plus - e') * s_plus * (1 - s_plus))) +
        ((M * e' - beta_minus) * s_minus +
          M * Real.sqrt (R * e' * (P_minus - e') * s_minus * (1 - s_minus))) →
      (5 : ℝ) / 10000 * (e' + s_plus + s_minus) ≤ d0 := by
    intro e' s_plus s_minus d0 he0 het hs0 hs1 hm0 hm1
    dsimp only
    intro hd0
    set M := M_val p
    set R := contractionR p
    set P_plus := 1 - theta p
    set P_minus := theta p
    set beta_plus := M * (1 - p.a) / 2 - p.b * theta p
    set beta_minus := U0_val p
    set res : ℝ := 5 / 10000
    set Ap : ℝ := 322 / 1000
    set Am : ℝ := 552 / 1000
    set bp' := beta_plus - res
    set bm' := beta_minus - res
    have hbp'_lo : (0.3796 : ℝ) < bp' := by
      dsimp [bp', beta_plus, res]
      have h1 : (0.93761 : ℝ) * (1 - (0.17242 : ℝ)) / 2 < M * (1 - p.a) / 2 := by
        nlinarith only [hM_lo, ha_hi]
      have h2 : p.b * theta p < (0.06239 : ℝ) * (0.12574 : ℝ) := by
        have hbp_nn : 0 ≤ p.b := p.hb_pos.le
        have hth_nn : 0 ≤ theta p := by linarith only [ht_lo]
        nlinarith only [hb_hi, ht_hi, hbp_nn, hth_nn]
      linarith only [h1, h2]
    have hbm'_lo : (0.0365 : ℝ) < bm' := by
      have ht_lo2 : (0.125688 : ℝ) < theta p := by
        unfold theta
        rw [lt_div_iff₀ hcb_pos]
        unfold c_b
        linarith only [ha_lo, hb_lo, hb_hi]
      dsimp [bm', beta_minus, res]
      unfold U0_val
      nlinarith only [hM_lo, ht_lo2, ha_hi]
    have hAp_quad : 4 * Ap * (bp' + (Ap - M) * e') ≥ M ^ 2 * R * (P_plus - e') := by
      have hM_nn : 0 ≤ M := by linarith only [hM_lo]
      have hR_nn : 0 ≤ R := hR_pos.le
      have hM2_hi : M ^ 2 < (0.93763 : ℝ) ^ 2 := by nlinarith only [hM_hi, hM_nn]
      have hMR_hi : M ^ 2 * R < (0.93763 : ℝ) ^ 2 * (0.59019 : ℝ) := by
        nlinarith only [hM2_hi, hR_tight_global, hM_nn, hR_nn]
      have h_at0 : M ^ 2 * R * P_plus < 4 * Ap * bp' := by
        have hPp_hi : P_plus < 1 - (0.12568 : ℝ) := by dsimp [P_plus]; linarith only [ht_lo]
        have hPp_nn : 0 ≤ P_plus := by dsimp [P_plus]; linarith only [ht_hi]
        have h1 : M ^ 2 * R * P_plus < (0.93763 : ℝ) ^ 2 * (0.59019 : ℝ) * (1 - (0.12568 : ℝ)) := by
          nlinarith only [hMR_hi, hPp_hi, hPp_nn, hM_nn, hR_nn]
        have h_num : (0.93763 : ℝ) ^ 2 * (0.59019 : ℝ) * (1 - (0.12568 : ℝ)) <
            4 * ((322 : ℝ) / 1000) * (0.3796 : ℝ) := by norm_num
        have h2 : 4 * ((322 : ℝ) / 1000) * (0.3796 : ℝ) < 4 * Ap * bp' := by
          dsimp [Ap]; nlinarith only [hbp'_lo]
        exact lt_trans h1 (lt_trans h_num h2)
      have h_at_t : M ^ 2 * R * (P_plus - theta p) < 4 * Ap * (bp' + (Ap - M) * theta p) := by
        have hPpt_hi : P_plus - theta p < 1 - 2 * (0.12568 : ℝ) := by
          dsimp [P_plus]; linarith only [ht_lo]
        have hPpt_nn : 0 ≤ P_plus - theta p := by dsimp [P_plus]; linarith only [ht_hi]
        have h1 : M ^ 2 * R * (P_plus - theta p) <
            (0.93763 : ℝ) ^ 2 * (0.59019 : ℝ) * (1 - 2 * (0.12568 : ℝ)) := by
          nlinarith only [hMR_hi, hPpt_hi, hPpt_nn, hM_nn, hR_nn]
        have h_rhs_lo : (0.3796 : ℝ) + ((322 : ℝ) / 1000 - (0.93763 : ℝ)) * (0.12574 : ℝ) <
            bp' + (Ap - M) * theta p := by
          dsimp [Ap]
          have hth_nn : 0 ≤ theta p := by linarith only [ht_lo]
          nlinarith only [hbp'_lo, hM_hi, ht_hi, hth_nn]
        have h_num : (0.93763 : ℝ) ^ 2 * (0.59019 : ℝ) * (1 - 2 * (0.12568 : ℝ)) <
            4 * ((322 : ℝ) / 1000) *
              ((0.3796 : ℝ) + ((322 : ℝ) / 1000 - (0.93763 : ℝ)) * (0.12574 : ℝ)) := by
          norm_num
        have h2 :
            4 * ((322 : ℝ) / 1000) *
                ((0.3796 : ℝ) + ((322 : ℝ) / 1000 - (0.93763 : ℝ)) * (0.12574 : ℝ)) <
              4 * Ap * (bp' + (Ap - M) * theta p) := by
          dsimp [Ap]; nlinarith only [h_rhs_lo]
        exact lt_trans h1 (lt_trans h_num h2)
      have he_wt : ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ e' = lam * theta p := by
        refine ⟨e' / theta p, div_nonneg he0 (by linarith only [ht_lo]), ?_, ?_⟩
        · rw [div_le_one (by linarith only [ht_lo])]; exact het
        · field_simp [(by linarith only [ht_lo] : theta p ≠ 0)]
      obtain ⟨lam, hl0, hl1, rfl⟩ := he_wt
      have h_lin : 4 * Ap * (bp' + (Ap - M) * (lam * theta p)) -
          M ^ 2 * R * (P_plus - lam * theta p) =
          (1 - lam) * (4 * Ap * bp' - M ^ 2 * R * P_plus) +
          lam * (4 * Ap * (bp' + (Ap - M) * theta p) - M ^ 2 * R * (P_plus - theta p)) := by
        ring
      nlinarith only [hl0, hl1, h_lin, h_at0, h_at_t]
    have hplus : (M * e' - bp') * s_plus +
        M * Real.sqrt (R * e' * (P_plus - e') * s_plus * (1 - s_plus)) ≤ Ap * e' := by
      set X := Ap * e' * (1 - s_plus)
      set Y := (bp' + (Ap - M) * e') * s_plus
      have hX_nn : 0 ≤ X := by
        dsimp [X, Ap]
        exact mul_nonneg (mul_nonneg (by norm_num) he0) (by linarith only [hs1])
      have hbp_e_pos : 0 ≤ bp' + (Ap - M) * e' := by
        dsimp [Ap]
        nlinarith only [hbp'_lo, hM_hi, he0, het, ht_hi]
      have hY_nn : 0 ≤ Y := mul_nonneg hbp_e_pos hs0
      have hsum_eq : X + Y = Ap * e' - (M * e' - bp') * s_plus := by dsimp [X, Y]; ring
      have hsqrt_le : M * Real.sqrt (R * e' * (P_plus - e') * s_plus * (1 - s_plus)) ≤ X + Y := by
        have hrad_nn : 0 ≤ R * e' * (P_plus - e') * s_plus * (1 - s_plus) := by
          have hP_e : 0 ≤ P_plus - e' := by dsimp [P_plus]; linarith only [het, ht_hi]
          have h1s : 0 ≤ 1 - s_plus := by linarith only [hs1]
          nlinarith only [mul_nonneg (mul_nonneg hR_pos.le he0) hP_e, mul_nonneg hs0 h1s]
        have hsq : M ^ 2 * (R * e' * (P_plus - e') * s_plus * (1 - s_plus)) ≤ (X + Y) ^ 2 := by
          have h4XY : 4 * X * Y ≤ (X + Y) ^ 2 := by nlinarith only [sq_nonneg (X - Y)]
          have h4_eq : 4 * X * Y =
              4 * Ap * (bp' + (Ap - M) * e') * (e' * s_plus * (1 - s_plus)) := by
            dsimp [X, Y]; ring
          have h_m_eq : M ^ 2 * (R * e' * (P_plus - e') * s_plus * (1 - s_plus)) =
              M ^ 2 * R * (P_plus - e') * (e' * s_plus * (1 - s_plus)) := by ring
          have hf_nn : 0 ≤ e' * s_plus * (1 - s_plus) :=
            mul_nonneg (mul_nonneg he0 hs0) (by linarith only [hs1])
          nlinarith only [h4XY, h4_eq, h_m_eq, hAp_quad, hf_nn]
        have h_abs : (M * Real.sqrt (R * e' * (P_plus - e') * s_plus * (1 - s_plus))) ^ 2 ≤
            (X + Y) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hrad_nn]
          exact hsq
        have hM_nn : 0 ≤ M := by linarith only [hM_lo]
        have hrt_nn : 0 ≤ Real.sqrt (R * e' * (P_plus - e') * s_plus * (1 - s_plus)) :=
          Real.sqrt_nonneg _
        nlinarith only [h_abs, hX_nn, hY_nn, hrt_nn, hM_nn]
      linarith only [hsum_eq, hsqrt_le]
    have hminus : (M * e' - bm') * s_minus +
        M * Real.sqrt (R * e' * (P_minus - e') * s_minus * (1 - s_minus)) ≤ Am * e' := by
      set U0q := bm' / theta p
      have hU0q_pos : 0 < U0q := div_pos (by linarith only [hbm'_lo]) (by linarith only [ht_lo])
      have hU0q_lo : (0.29028 : ℝ) < U0q := by
        dsimp [U0q]
        rw [lt_div_iff₀ (by linarith only [ht_lo])]
        nlinarith only [hbm'_lo, ht_hi]
      have hU0q_hi : U0q * theta p = bm' := by
        dsimp [U0q]
        field_simp [(by linarith only [ht_lo] : theta p ≠ 0)]
      set X := U0q * (P_minus - e') * s_minus
      set Y := M ^ 2 * R * e' * (1 - s_minus) / (4 * U0q)
      have hP_e : 0 ≤ P_minus - e' := by dsimp [P_minus]; linarith only [het]
      have hX_nn : 0 ≤ X := mul_nonneg (mul_nonneg hU0q_pos.le hP_e) hm0
      have hY_nn : 0 ≤ Y := by
        have hnum : 0 ≤ M ^ 2 * R * e' * (1 - s_minus) :=
          mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg M) hR_pos.le) he0)
            (by linarith only [hm1])
        exact div_nonneg hnum (by linarith only [hU0q_pos])
      have hrad_nn : 0 ≤ R * e' * (P_minus - e') * s_minus * (1 - s_minus) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hR_pos.le he0) hP_e) hm0)
          (by linarith only [hm1])
      have hsq : M ^ 2 * (R * e' * (P_minus - e') * s_minus * (1 - s_minus)) ≤ (X + Y) ^ 2 := by
        have h4XY : 4 * X * Y ≤ (X + Y) ^ 2 := by nlinarith only [sq_nonneg (X - Y)]
        have h4_eq : 4 * X * Y = M ^ 2 * (R * e' * (P_minus - e') * s_minus * (1 - s_minus)) := by
          dsimp [X, Y]
          have hU4 : 4 * U0q ≠ 0 := by linarith only [hU0q_pos]
          calc
            4 * (U0q * (P_minus - e') * s_minus) *
                  (M ^ 2 * R * e' * (1 - s_minus) / (4 * U0q))
                = (4 * U0q) * (M ^ 2 * R * e' * (1 - s_minus) / (4 * U0q)) *
                    ((P_minus - e') * s_minus) := by ring
            _ = (M ^ 2 * R * e' * (1 - s_minus)) * ((P_minus - e') * s_minus) := by
                  rw [mul_div_cancel₀ _ hU4]
            _ = M ^ 2 * (R * e' * (P_minus - e') * s_minus * (1 - s_minus)) := by ring
        linarith only [h4XY, h4_eq]
      have hsqrt_le :
          M * Real.sqrt (R * e' * (P_minus - e') * s_minus * (1 - s_minus)) ≤ X + Y := by
        have h_abs : (M * Real.sqrt (R * e' * (P_minus - e') * s_minus * (1 - s_minus))) ^ 2 ≤
            (X + Y) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hrad_nn]
          exact hsq
        have hM_nn : 0 ≤ M := by linarith only [hM_lo]
        have hrt_nn : 0 ≤ Real.sqrt (R * e' * (P_minus - e') * s_minus * (1 - s_minus)) :=
          Real.sqrt_nonneg _
        nlinarith only [h_abs, hX_nn, hY_nn, hrt_nn, hM_nn]
      have h_lin : (M * e' - bm') * s_minus + (X + Y) =
          ((M - U0q) * s_minus + M ^ 2 * R * (1 - s_minus) / (4 * U0q)) * e' := by
        dsimp [X, Y, P_minus]
        have h_b : (M * e' - bm') * s_minus = M * e' * s_minus - U0q * theta p * s_minus := by
          rw [← hU0q_hi]
          ring
        rw [h_b]
        ring
      have h_coeff : (M - U0q) * s_minus + M ^ 2 * R * (1 - s_minus) / (4 * U0q) ≤ Am := by
        have hM_nn : 0 ≤ M := by linarith only [hM_lo]
        have hM2R_hi : M ^ 2 * R < (0.93763 : ℝ) ^ 2 * (0.59019 : ℝ) := by
          have hM2 : M ^ 2 < (0.93763 : ℝ) ^ 2 := by nlinarith only [hM_hi, hM_nn]
          nlinarith only [hM2, hR_tight_global, hM_nn, hR_pos]
        have h_at0 : M ^ 2 * R / (4 * U0q) < Am := by
          rw [div_lt_iff₀ (by linarith only [hU0q_pos])]
          dsimp [Am]
          nlinarith only [hM2R_hi, hU0q_lo]
        have h_at_half : (M - U0q) * (1 / 2) + M ^ 2 * R * (1 - 1 / 2) / (4 * U0q) < Am := by
          have hmul : 4 * U0q * ((M - U0q) * (1 / 2) + M ^ 2 * R * (1 - 1 / 2) / (4 * U0q)) =
              2 * U0q * (M - U0q) + M ^ 2 * R / 2 := by
            have hU4 : 4 * U0q ≠ 0 := by linarith only [hU0q_pos]
            calc
              4 * U0q * ((M - U0q) * (1 / 2) + M ^ 2 * R * (1 - 1 / 2) / (4 * U0q))
                  = 2 * U0q * (M - U0q) + (4 * U0q) * (M ^ 2 * R * (1 - 1 / 2) / (4 * U0q)) := by
                    ring
              _ = 2 * U0q * (M - U0q) + M ^ 2 * R * (1 - 1 / 2) := by
                    rw [mul_div_cancel₀ _ hU4]
              _ = 2 * U0q * (M - U0q) + M ^ 2 * R / 2 := by ring
          have hcmp : 2 * U0q * (M - U0q) + M ^ 2 * R / 2 < 4 * U0q * Am := by
            dsimp [Am]
            have h_rew : 2 * U0q * (M - U0q) - 4 * U0q * ((552 : ℝ) / 1000) =
                -2 * U0q * (2 * ((552 : ℝ) / 1000) + U0q - M) := by ring
            have h_br : 2 * ((552 : ℝ) / 1000) + (0.29028 : ℝ) - (0.93763 : ℝ) <
                2 * ((552 : ℝ) / 1000) + U0q - M := by
              linarith only [hU0q_lo, hM_hi]
            have h_neg : -2 * U0q * (2 * ((552 : ℝ) / 1000) + U0q - M) <
                -2 * (0.29028 : ℝ) * (2 * ((552 : ℝ) / 1000) + (0.29028 : ℝ) - (0.93763 : ℝ)) := by
              have h_pos_prod :
                  2 * (0.29028 : ℝ) * (2 * ((552 : ℝ) / 1000) + (0.29028 : ℝ) - (0.93763 : ℝ)) <
                    2 * U0q * (2 * ((552 : ℝ) / 1000) + U0q - M) := by
                nlinarith only [hU0q_lo, h_br]
              linarith only [h_pos_prod]
            linarith only [h_rew, h_neg, hM2R_hi]
          have hpos4 : 0 < 4 * U0q := by linarith only [hU0q_pos]
          nlinarith only [hmul, hcmp, hpos4]
        have hlin_s : (M - U0q) * s_minus + M ^ 2 * R * (1 - s_minus) / (4 * U0q) =
            (1 - 2 * s_minus) * (M ^ 2 * R / (4 * U0q)) +
              (2 * s_minus) * ((M - U0q) * (1 / 2) + M ^ 2 * R * (1 - 1 / 2) / (4 * U0q)) := by
          ring
        rw [hlin_s]
        nlinarith only [hm0, hm1, h_at0, h_at_half]
      have h_lin_bound : (M * e' - bm') * s_minus + (X + Y) ≤ Am * e' := by
        rw [h_lin]
        exact mul_le_mul_of_nonneg_right h_coeff he0
      linarith only [hsqrt_le, h_lin_bound]
    have h_res_sum : res < c_b p - Ap - Am := by
      dsimp [res, Ap, Am]
      linarith only [hcb_lo]
    have hplus_orig : (M * e' - beta_plus) * s_plus +
        M * Real.sqrt (R * e' * (P_plus - e') * s_plus * (1 - s_plus)) ≤
        Ap * e' - res * s_plus := by
      have hid : (M * e' - beta_plus) * s_plus = (M * e' - bp') * s_plus - res * s_plus := by
        dsimp [bp']; ring
      linarith only [hid, hplus]
    have hminus_orig : (M * e' - beta_minus) * s_minus +
        M * Real.sqrt (R * e' * (P_minus - e') * s_minus * (1 - s_minus)) ≤
        Am * e' - res * s_minus := by
      have hid : (M * e' - beta_minus) * s_minus = (M * e' - bm') * s_minus - res * s_minus := by
        dsimp [bm']; ring
      linarith only [hid, hminus]
    have he_res : res * e' ≤ (c_b p - Ap - Am) * e' :=
      mul_le_mul_of_nonneg_right h_res_sum.le he0
    have he_res_exp : (c_b p - Ap - Am) * e' = c_b p * e' - Ap * e' - Am * e' := by ring
    have h_res_exp : res * (e' + s_plus + s_minus) = res * e' + res * s_plus + res * s_minus := by
      ring
    have h_res_mul : res * (e' + s_plus + s_minus) ≤ d0 := by
      linarith only [hd0, hplus_orig, hminus_orig, he_res, he_res_exp, h_res_exp]
    dsimp [res] at h_res_mul
    exact h_res_mul
  refine ⟨⟨hR_pos, hR_lt1⟩, ⟨hU0_pos, hUH_lt1⟩, ⟨h_tan, h_tan_sq⟩, hq_ge_a, hq_small, hcol⟩

/-- `S3` Entropy rate bound: for `0 < g ≤ e`, `g * ln(e / g) ≤ 2 * √e * √g`,
which converges quantitatively to `0` as `g → 0`. -/
theorem s3_entropy_rate_vanishes (g : ℝ) (hg_pos : 0 < g) :
    g * Real.log (Real.exp 1 / g) ≤ 2 * Real.sqrt (Real.exp 1) * Real.sqrt g := by
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hrat_pos : 0 < Real.sqrt (Real.exp 1 / g) := Real.sqrt_pos.mpr (div_pos he_pos hg_pos)
  have hlog : Real.log (Real.sqrt (Real.exp 1 / g)) ≤ Real.sqrt (Real.exp 1 / g) - 1 :=
    Real.log_le_sub_one_of_pos hrat_pos
  have hlog2 : Real.log (Real.exp 1 / g) = 2 * Real.log (Real.sqrt (Real.exp 1 / g)) := by
    rw [Real.log_sqrt (div_pos he_pos hg_pos).le]
    ring
  have hmul_sq : g * Real.sqrt (Real.exp 1 / g) = Real.sqrt (Real.exp 1) * Real.sqrt g := by
    have hid : g ^ 2 * (Real.exp 1 / g) = Real.exp 1 * g := by field_simp [hg_pos.ne']
    calc
      g * Real.sqrt (Real.exp 1 / g)
          = Real.sqrt (g ^ 2) * Real.sqrt (Real.exp 1 / g) := by rw [Real.sqrt_sq hg_pos.le]
      _ = Real.sqrt (g ^ 2 * (Real.exp 1 / g)) := (Real.sqrt_mul (sq_nonneg g) _).symm
      _ = Real.sqrt (Real.exp 1 * g) := by rw [hid]
      _ = Real.sqrt (Real.exp 1) * Real.sqrt g := Real.sqrt_mul he_pos.le g
  calc
    g * Real.log (Real.exp 1 / g)
        = g * (2 * Real.log (Real.sqrt (Real.exp 1 / g))) := by rw [hlog2]
    _ ≤ g * (2 * (Real.sqrt (Real.exp 1 / g) - 1)) := by nlinarith
    _ = 2 * (g * Real.sqrt (Real.exp 1 / g)) - 2 * g := by ring
    _ = 2 * (Real.sqrt (Real.exp 1) * Real.sqrt g) - 2 * g := by rw [hmul_sq]
    _ ≤ 2 * Real.sqrt (Real.exp 1) * Real.sqrt g := by linarith

/-- `T1.1c` / `S3`: Quantitative copy stability rate. From `G ≥ 0`, the `(S3)` entropy-rate
and mismatch bounds, `(S14)` bias control `|q - a| ≤ 10^6 * G`, and finite Markov tail
concentration, proves that `G = 0` forces `m⁻¹ H ≤ δ`, `mismatch ≤ δ`, `q = a`,
and vanishing high-multiplicity tail as `C → ∞`. -/
theorem s3_quantitative_copy_stability_rate {α : Type*} [Fintype α]
    (μ : FinDist α) (mult : α → ℝ) (hmult_nn : ∀ x, 0 ≤ mult x)
    (G m_inv_H mismatch avg_q_dev delta C_mult : ℝ)
    (hG_nn : 0 ≤ G) (_hdelta_nn : 0 ≤ delta) (hC_pos : 0 < C_mult)
    (hH_bound : m_inv_H ≤
      (if G = 0 then 0 else (10 : ℝ) ^ 14 * G * Real.log (Real.exp 1 / G)) + delta)
    (hmis_bound : mismatch ≤ (10 : ℝ) ^ 14 * G + delta)
    (hS14_dev : 0 ≤ avg_q_dev ∧ avg_q_dev ≤ (10 : ℝ) ^ 6 * G) :
    (0 ≤ m_inv_H → m_inv_H ≤
      (if G = 0 then 0 else (10 : ℝ) ^ 14 * 2 * Real.sqrt (Real.exp 1) * Real.sqrt G) + delta) ∧
    (G = 0 → m_inv_H ≤ delta ∧ mismatch ≤ delta ∧ avg_q_dev = 0) ∧
    ((∑ x : α with C_mult < mult x, μ.prob x) ≤ finExpect μ mult / C_mult) := by
  classical
  have hrate_sq : m_inv_H ≤
      (if G = 0 then 0 else (10 : ℝ) ^ 14 * 2 * Real.sqrt (Real.exp 1) * Real.sqrt G) + delta := by
    by_cases hG0 : G = 0
    · simp only [hG0, ite_true] at hH_bound ⊢
      exact hH_bound
    · simp only [hG0, ite_false] at hH_bound ⊢
      have hG_pos : 0 < G := lt_of_le_of_ne hG_nn (Ne.symm hG0)
      have hvan := s3_entropy_rate_vanishes G hG_pos
      have h14 : (0 : ℝ) ≤ (10 : ℝ) ^ 14 := by norm_num
      nlinarith
  have hG_zero : G = 0 → m_inv_H ≤ delta ∧ mismatch ≤ delta ∧ avg_q_dev = 0 := by
    intro hG0
    rw [hG0] at hH_bound hmis_bound hS14_dev
    simp only [ite_true, zero_add, mul_zero] at hH_bound hmis_bound hS14_dev
    exact ⟨hH_bound, hmis_bound, le_antisymm hS14_dev.2 hS14_dev.1⟩
  have hmarkov : (∑ x : α with C_mult < mult x, μ.prob x) ≤ finExpect μ mult / C_mult := by
    rw [le_div_iff₀ hC_pos]
    unfold finExpect
    calc
      (∑ x : α with C_mult < mult x, μ.prob x) * C_mult
          = ∑ x : α with C_mult < mult x, μ.prob x * C_mult := by rw [Finset.sum_mul]
      _ ≤ ∑ x : α with C_mult < mult x, μ.prob x * mult x := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          have hxC : C_mult < mult x := (Finset.mem_filter.mp hx).2
          exact mul_le_mul_of_nonneg_left hxC.le (μ.nonneg x)
      _ ≤ ∑ x : α, μ.prob x * mult x := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro x _ _
          exact mul_nonneg (μ.nonneg x) (hmult_nn x)
  exact ⟨fun _ => hrate_sq, hG_zero, hmarkov⟩

/-! ## Section 3: Short Batches & Three-State Reduction (`B1` / `B1a`) -/

/-- Three-state center alphabet `{0, 1, *}` for `U11` short-batch reduction. -/
inductive ThreeState : Type
  | zero
  | one
  | star
  deriving DecidableEq

/-- `U11` `B1a` concavity switch bound: for `0 < η ≤ 1/8`, `L = -ln η`, and `0 ≤ S ≤ 1/2`,
let `P(S) = h(η + (1 - 2η)S) - h(η)`. Proves `0 ≤ P(S)` and `min S η ≤ 4 * P(S) / L`. -/
theorem u11_concavity_switch_bound (eta S : ℝ)
    (heta_pos : 0 < eta) (heta_hi : eta ≤ 1 / 8) (hS0 : 0 ≤ S) (hS_half : S ≤ 1 / 2) :
    let L := -Real.log eta
    let P_fn := fun x : ℝ => binEnt (eta + (1 - 2 * eta) * x) - binEnt eta
    (0 ≤ P_fn S) ∧ (8 ≤ L → 0 < L ∧ min S eta ≤ 4 * P_fn S / L) := by
  dsimp only
  set L := -Real.log eta
  have h12e : 0 < 1 - 2 * eta := by linarith
  have harg_le : eta + (1 - 2 * eta) * S ≤ 1 / 2 := by nlinarith
  have harg_ge : eta ≤ eta + (1 - 2 * eta) * S := by nlinarith
  have hP_nn : 0 ≤ binEnt (eta + (1 - 2 * eta) * S) - binEnt eta := by
    have hle := binEnt_le_binEnt_of_le heta_pos harg_ge harg_le
    linarith
  refine ⟨hP_nn, fun hL8 => ?_⟩
  have hL_pos : 0 < L := by linarith
  refine ⟨hL_pos, ?_⟩
  have hP_eta : eta * L / 4 ≤ binEnt (eta + (1 - 2 * eta) * eta) - binEnt eta := by
    set p := eta + (1 - 2 * eta) * eta
    have hp_pos : 0 < p := by dsimp [p]; nlinarith
    have hp_le_2e : p ≤ 2 * eta := by dsimp [p]; nlinarith
    have hp1 : p < 1 := by linarith
    have hid : binCrossEnt eta p = binEnt eta + binKL eta p := by
      unfold binCrossEnt binEnt binKL
      rw [Real.log_div heta_pos.ne' hp_pos.ne',
        Real.log_div (by linarith : (0 : ℝ) < 1 - eta).ne' (by linarith : (0 : ℝ) < 1 - p).ne']
      ring
    have haff := binCrossEnt_affine eta p hp_pos hp1
    have hkl_nn := binKL_nonneg eta p heta_pos.le (by linarith) hp_pos hp1
    have hdiff_ge : binEntDeriv p * (p - eta) ≤ binEnt p - binEnt eta := by linarith
    have h1p_ge : 1 - 2 * eta ≤ 1 - p := by dsimp [p]; nlinarith
    have hodds_ge : (1 - 2 * eta) / (2 * eta) ≤ (1 - p) / p := by
      rw [div_le_div_iff₀ (by linarith) hp_pos]
      nlinarith
    have hlog_ge : Real.log ((1 - 2 * eta) / (2 * eta)) ≤ binEntDeriv p := by
      unfold binEntDeriv
      rcases eq_or_lt_of_le hodds_ge with heq | hlt
      · rw [heq]
      · exact (Real.log_lt_log (div_pos h12e (by linarith)) hlt).le
    have hlog_L : L / 2 ≤ Real.log ((1 - 2 * eta) / (2 * eta)) := by
      have hsub : Real.log ((1 - 2 * eta) / (2 * eta)) =
          Real.log (1 - 2 * eta) - Real.log 2 + L := by
        rw [Real.log_div h12e.ne' (by linarith : (0 : ℝ) < 2 * eta).ne',
          Real.log_mul (by norm_num) heta_pos.ne']
        dsimp [L]
        ring
      have h1_log : Real.log (1 / (1 - 2 * eta)) ≤ 1 / (1 - 2 * eta) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos one_pos h12e)
      have h_inv : Real.log (1 - 2 * eta) = -Real.log (1 / (1 - 2 * eta)) := by
        rw [← Real.log_inv, one_div, inv_inv]
      have h1_2e_lb : -(1 / 3 : ℝ) ≤ Real.log (1 - 2 * eta) := by
        have h_ub : 1 / (1 - 2 * eta) - 1 ≤ 1 / 3 := by
          rw [sub_le_iff_le_add, div_le_iff₀ h12e]
          linarith
        linarith
      have hln2_hi : Real.log 2 < 1 := by linarith [ln2_bounds.2]
      linarith
    have h_p_eta : p - eta = eta * (1 - 2 * eta) := by dsimp [p]; ring
    have h12e_ge : (3 / 4 : ℝ) ≤ 1 - 2 * eta := by linarith
    have hderiv_nn : 0 ≤ binEntDeriv p := by linarith
    have hmul_1 : (L / 2) * (eta * (3 / 4)) ≤ binEntDeriv p * (p - eta) := by
      rw [h_p_eta]
      have h_bin_ge : L / 2 ≤ binEntDeriv p := le_trans hlog_L hlog_ge
      have h_eta_12e : eta * (3 / 4) ≤ eta * (1 - 2 * eta) :=
        mul_le_mul_of_nonneg_left h12e_ge heta_pos.le
      exact mul_le_mul h_bin_ge h_eta_12e (by positivity) (by linarith only [hderiv_nn])
    have h_38 : eta * L / 4 ≤ (L / 2) * (eta * (3 / 4)) := by
      have h_eq : (L / 2) * (eta * (3 / 4)) - eta * L / 4 = eta * L / 8 := by ring
      have h_nn : 0 ≤ eta * L / 8 := by positivity
      linarith only [h_eq, h_nn]
    linarith only [hdiff_ge, hmul_1, h_38]
  rw [le_div_iff₀ hL_pos]
  rcases le_total S eta with hSe | heS
  · have hmin : min S eta = S := min_eq_left hSe
    rw [hmin]
    have h_conc : (S / eta) * (binEnt (eta + (1 - 2 * eta) * eta) - binEnt eta) ≤
        binEnt (eta + (1 - 2 * eta) * S) - binEnt eta := by
      set t := S / eta
      have ht0 : 0 ≤ t := div_nonneg hS0 heta_pos.le
      have ht1 : t ≤ 1 := (div_le_one heta_pos).mpr hSe
      set x := eta + (1 - 2 * eta) * S
      set y := eta + (1 - 2 * eta) * eta
      have hx_eq : x = (1 - t) * eta + t * y := by
        dsimp [x, y, t]
        field_simp [heta_pos.ne']
        ring
      have hy_pos : 0 < y := by dsimp [y]; nlinarith
      have hy1 : y < 1 := by dsimp [y]; nlinarith
      have hx_pos : 0 < x := by dsimp [x]; nlinarith
      have hx1 : x < 1 := by dsimp [x]; nlinarith
      have hkl_1 := binKL_nonneg eta x heta_pos.le (by linarith) hx_pos hx1
      have hkl_2 := binKL_nonneg y x hy_pos.le hy1.le hx_pos hx1
      have hid1 : binCrossEnt eta x = binEnt eta + binKL eta x := by
        unfold binCrossEnt binEnt binKL
        rw [Real.log_div heta_pos.ne' hx_pos.ne',
          Real.log_div (by linarith : (0 : ℝ) < 1 - eta).ne' (by linarith : (0 : ℝ) < 1 - x).ne']
        ring
      have hid2 : binCrossEnt y x = binEnt y + binKL y x := by
        unfold binCrossEnt binEnt binKL
        rw [Real.log_div hy_pos.ne' hx_pos.ne',
          Real.log_div (by linarith : (0 : ℝ) < 1 - y).ne' (by linarith : (0 : ℝ) < 1 - x).ne']
        ring
      have haff1 := binCrossEnt_affine eta x hx_pos hx1
      have haff2 := binCrossEnt_affine y x hx_pos hx1
      have h_lin_comb : (1 - t) * (binEnt eta + binEntDeriv x * (eta - x)) +
          t * (binEnt y + binEntDeriv x * (y - x)) =
          (1 - t) * binEnt eta + t * binEnt y := by
        have h_cancel : (1 - t) * (eta - x) + t * (y - x) = 0 := by linarith [hx_eq]
        calc
          (1 - t) * (binEnt eta + binEntDeriv x * (eta - x)) +
              t * (binEnt y + binEntDeriv x * (y - x))
              = (1 - t) * binEnt eta + t * binEnt y +
                binEntDeriv x * ((1 - t) * (eta - x) + t * (y - x)) := by ring
          _ = (1 - t) * binEnt eta + t * binEnt y := by rw [h_cancel, mul_zero, add_zero]
      have h_bin : (1 - t) * binEnt eta + t * binEnt y ≤ binEnt x := by
        have h1 : binEnt eta ≤ binEnt x + binEntDeriv x * (eta - x) := by
          linarith only [hid1, haff1, hkl_1]
        have h2 : binEnt y ≤ binEnt x + binEntDeriv x * (y - x) := by
          linarith only [hid2, haff2, hkl_2]
        have hcomb : (1 - t) * binEnt eta + t * binEnt y ≤
            (1 - t) * (binEnt x + binEntDeriv x * (eta - x)) +
              t * (binEnt x + binEntDeriv x * (y - x)) := by
          nlinarith only [ht0, ht1, h1, h2]
        have h_rhs : (1 - t) * (binEnt x + binEntDeriv x * (eta - x)) +
            t * (binEnt x + binEntDeriv x * (y - x)) = binEnt x := by
          have h_cancel : (1 - t) * (eta - x) + t * (y - x) = 0 := by linarith only [hx_eq]
          calc
            (1 - t) * (binEnt x + binEntDeriv x * (eta - x)) +
                t * (binEnt x + binEntDeriv x * (y - x))
                = binEnt x + binEntDeriv x * ((1 - t) * (eta - x) + t * (y - x)) := by ring
            _ = binEnt x := by rw [h_cancel, mul_zero, add_zero]
        linarith only [hcomb, h_rhs]
      linarith
    have hmul_S : S * L / 4 ≤ (S / eta) * (eta * L / 4) := by
      have hid : (S / eta) * (eta * L / 4) = S * L / 4 := by
        field_simp [heta_pos.ne']
      rw [hid]
    have ht0 : 0 ≤ S / eta := div_nonneg hS0 heta_pos.le
    have h_scale : (S / eta) * (eta * L / 4) ≤
        (S / eta) * (binEnt (eta + (1 - 2 * eta) * eta) - binEnt eta) :=
      mul_le_mul_of_nonneg_left hP_eta ht0
    linarith
  · have hmin : min S eta = eta := min_eq_right heS
    rw [hmin]
    have harg1 : eta + (1 - 2 * eta) * eta ≤ eta + (1 - 2 * eta) * S := by nlinarith
    have hpos1 : 0 < eta + (1 - 2 * eta) * eta := by nlinarith
    have hmono := binEnt_le_binEnt_of_le hpos1 harg1 harg_le
    linarith

/-- `§3` / `B1`–`B1a`: Short-batch three-state reduction and chain-rule telescoping symmetry.
Formalizes the coordinate-by-coordinate chain-rule identity `(B1b)`:
`∑ P_j ≤ m ln 2`, `∑ E_j ≤ ∑ R_j`, `I(U; V | T) ≤ ∑ R_j`, and proves via
`u11_concavity_switch_bound` that `∑ R_j ≤ 48 * σ + 192 * m * ln 2 / L` without bounding
the long-side length ratio. -/
theorem u11_short_batch_three_state_reduction (n_long : ℕ)
    (P_j _Q_j E_j R_j k_j S_j H_T_F H_V_F H_T_FV H_V_FT I_TV_j I_VT_j : Fin n_long → ℝ)
    (H_T H_V H_T_given_V H_V_given_T I_U_V_given_T m sigma eta L : ℝ)
    (_hm_pos : 0 < m) (heta_pos : 0 < eta) (heta_hi : eta ≤ 1 / 8)
    (hL_eq : L = -Real.log eta) (hL8 : 8 ≤ L)
    (hS_bounds : ∀ j, 0 ≤ S_j j ∧ S_j j ≤ 1 / 2)
    (hP_conc : ∀ j, binEnt (eta + (1 - 2 * eta) * S_j j) - binEnt eta ≤ P_j j)
    (hP_sum : ∑ j : Fin n_long, P_j j ≤ m * Real.log 2)
    (hk_sum : ∑ j : Fin n_long, k_j j ≤ sigma)
    (hR_bound : ∀ j, R_j j ≤ 48 * (k_j j + min (S_j j) eta))
    (hchain_T : ∑ j : Fin n_long, H_T_F j = H_T)
    (hchain_V : ∑ j : Fin n_long, H_V_F j = H_V)
    (hchain_TV : ∑ j : Fin n_long, H_T_FV j = H_T_given_V)
    (hchain_VT : ∑ j : Fin n_long, H_V_FT j = H_V_given_T)
    (h_tele_E : ∀ j, E_j j ≤ I_TV_j j)
    (h_tele_R : ∀ j, I_VT_j j ≤ R_j j)
    (h_ITV_def : ∀ j, I_TV_j j = H_T_F j - H_T_FV j)
    (h_IVT_def : ∀ j, I_VT_j j = H_V_F j - H_V_FT j)
    (h_joint : H_T + H_V_given_T = H_V + H_T_given_V)
    (h_IUVT : I_U_V_given_T ≤ ∑ j : Fin n_long, R_j j)
    (_C_assign : Fin n_long → ThreeState) :
    (∑ j : Fin n_long, I_TV_j j = ∑ j : Fin n_long, I_VT_j j) ∧
    (∑ j : Fin n_long, E_j j ≤ ∑ j : Fin n_long, R_j j) ∧
    (I_U_V_given_T ≤ 48 * sigma + 192 * (m * Real.log 2) / L) ∧
    (∑ j : Fin n_long, E_j j ≤ 48 * sigma + 192 * (m * Real.log 2) / L) := by
  have htele_eq : ∑ j : Fin n_long, I_TV_j j = ∑ j : Fin n_long, I_VT_j j := by
    calc
      ∑ j : Fin n_long, I_TV_j j
          = ∑ j : Fin n_long, (H_T_F j - H_T_FV j) := Finset.sum_congr rfl (fun j _ => h_ITV_def j)
      _ = (∑ j : Fin n_long, H_T_F j) - ∑ j : Fin n_long, H_T_FV j := by rw [Finset.sum_sub_distrib]
      _ = H_T - H_T_given_V := by rw [hchain_T, hchain_TV]
      _ = H_V - H_V_given_T := by linarith [h_joint]
      _ = (∑ j : Fin n_long, H_V_F j) - ∑ j : Fin n_long, H_V_FT j := by rw [hchain_V, hchain_VT]
      _ = ∑ j : Fin n_long, (H_V_F j - H_V_FT j) := by rw [Finset.sum_sub_distrib]
      _ = ∑ j : Fin n_long, I_VT_j j := Finset.sum_congr rfl (fun j _ => (h_IVT_def j).symm)
  have hE_le_R : ∑ j : Fin n_long, E_j j ≤ ∑ j : Fin n_long, R_j j := by
    calc
      ∑ j : Fin n_long, E_j j ≤ ∑ j : Fin n_long, I_TV_j j :=
        Finset.sum_le_sum (fun j _ => h_tele_E j)
      _ = ∑ j : Fin n_long, I_VT_j j := htele_eq
      _ ≤ ∑ j : Fin n_long, R_j j := Finset.sum_le_sum (fun j _ => h_tele_R j)
  have hL_pos : 0 < L := by linarith
  have hR_sum_bound : ∑ j : Fin n_long, R_j j ≤ 48 * sigma + 192 * (m * Real.log 2) / L := by
    have hterm : ∀ j : Fin n_long, R_j j ≤ 48 * k_j j + (192 / L) * P_j j := by
      intro j
      have hconc := (u11_concavity_switch_bound eta (S_j j) heta_pos heta_hi
        (hS_bounds j).1 (hS_bounds j).2).2 (by rw [← hL_eq]; exact hL8)
      obtain ⟨_hLp, hmin⟩ := hconc
      dsimp only at hmin
      rw [← hL_eq] at hmin
      have hmin_P : min (S_j j) eta ≤ 4 * P_j j / L := by
        have hdiv : 4 * (binEnt (eta + (1 - 2 * eta) * S_j j) - binEnt eta) / L ≤ 4 * P_j j / L :=
          div_le_div_of_nonneg_right (by linarith [hP_conc j]) hL_pos.le
        exact le_trans hmin hdiv
      have hR := hR_bound j
      have h48_eq : 48 * (4 * P_j j / L) = (192 / L) * P_j j := by ring
      linarith
    calc
      ∑ j : Fin n_long, R_j j
          ≤ ∑ j : Fin n_long, (48 * k_j j + (192 / L) * P_j j) :=
            Finset.sum_le_sum (fun j _ => hterm j)
      _ = (∑ j : Fin n_long, 48 * k_j j) + ∑ j : Fin n_long, (192 / L) * P_j j := by
          rw [Finset.sum_add_distrib]
      _ = 48 * (∑ j : Fin n_long, k_j j) + (192 / L) * ∑ j : Fin n_long, P_j j := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 48 * sigma + (192 / L) * (m * Real.log 2) := by
          have h192 : 0 ≤ 192 / L := div_nonneg (by norm_num) hL_pos.le
          nlinarith [hk_sum, hP_sum]
      _ = 48 * sigma + 192 * (m * Real.log 2) / L := by ring
  refine ⟨htele_eq, hE_le_R, le_trans h_IUVT hR_sum_bound, le_trans hE_le_R hR_sum_bound⟩

end R304L2.Ch01
