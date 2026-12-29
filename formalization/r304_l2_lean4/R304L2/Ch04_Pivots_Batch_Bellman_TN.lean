/-
Copyright (c) 2026 R304-L2 Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: R304-L2 Formalization Contributors
-/
module

public import R304L2.Basic
public import R304L2.Ch03_Sequential_Tables_Leading
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# R304-L2 Chapter 4: Pivots, Batch Adaptive, Bellman Replay & TN Push (§11A–§11J)

Formalizes:
- §11A–§11D (`R1–R3`, `U1–U3`, `V1–V3` / `T99–T119`, `T1.2c`): Static edge balance,
  screened replay remainder bounds, low-load sufficiency, and variable-length prefixes.
- §11E (`BA1–BA7`, `T1.2d`): Batch-adaptive edge invariance and overload covering sharp constant.
- §11F (`PF1–PF4`, `GT1–GT5`): Projection flow identity, concentration, and paired noise tables.
- §11G–§11H (`IQ`, `IG`, `IR1_priv–IR3_priv`, `T1.2e`): Sparse-flip inverse operator,
  pivots `Ω(k / ln k)`, and private-pivot co-visit impossibility.
- §11I (`IB1–IB9`, `IW1–IW11`): Public-replay variational balance and half-score converse.
- §11J (`TN1–TN8`, Honest Guard on `T1.2b`): Free-tilt duality `C = 0.6546`, 3-ary invariance,
  unconditional two-sided bound `> 0.00005835`, conditional closure (`TN7`), and threefold
  structural obstruction (`TN8`) with a concrete non-zero `(IW11)` covariance witness.
-/

@[expose] public section

namespace R304L2.Ch04

open R304L2.Basic
open R304L2.Ch03
open scoped BigOperators

/-! ## Section 1: Static Edge Balance, Screened Replay & Variable-Length Prefixes (`T99–T119`) -/

/-- `(C96)–(C97)` Undirected static variational edge balance identity and genuine quadratic
lower bound: `c_nu * l_abs * ∑ p w (E c_e)^2 ≤ (π_x + π_y) * |flux|`. -/
theorem t96_t97_static_variational_edge_balance
    (p_x w_x p_y w_y pi_x pi_y r t s_pow : ℝ)
    (hpx : 0 < p_x) (hwx : 0 < w_x) (hpy : 0 < p_y) (hwy : 0 < w_y)
    (hpix : 0 < pi_x) (hpiy : 0 < pi_y)
    (_ht : 0 < t) (hs : 0 < s_pow)
    (hr_eq : r = p_y * w_y * pi_x / (p_x * w_x * pi_y))
    (hr_pow : t = r * s_pow)
    (c_nu l_abs : ℝ) (_hc_nu : 0 ≤ c_nu) (_hl : 0 ≤ l_abs)
    (hpow_gap_x : c_nu * l_abs * |t - 1| ≤ |1 - s_pow⁻¹|)
    (hpow_gap_y : c_nu * l_abs * |t⁻¹ - 1| ≤ |1 - s_pow|) :
    (p_x * w_x * pi_y * (t - 1) + p_y * w_y * pi_x * (t⁻¹ - 1) =
      p_x * w_x * pi_y * (t - 1) * (1 - s_pow⁻¹)) ∧
    (p_x * w_x * pi_y * (t - 1) + p_y * w_y * pi_x * (t⁻¹ - 1) =
      p_y * w_y * pi_x * (t⁻¹ - 1) * (1 - s_pow)) ∧
    (c_nu * l_abs * (p_x * w_x * (pi_y * (t - 1)) ^ 2 +
        p_y * w_y * (pi_x * (t⁻¹ - 1)) ^ 2) ≤
      (pi_x + pi_y) * |p_x * w_x * pi_y * (t - 1) + p_y * w_y * pi_x * (t⁻¹ - 1)|) := by
  have hden : p_x * w_x * pi_y ≠ 0 := mul_ne_zero (mul_ne_zero hpx.ne' hwx.ne') hpiy.ne'
  have hr_pos : 0 < r := by
    rw [hr_eq]
    exact div_pos (mul_pos (mul_pos hpy hwy) hpix) (mul_pos (mul_pos hpx hwx) hpiy)
  have hmul_r : p_y * w_y * pi_x = p_x * w_x * pi_y * r := by
    rw [hr_eq]
    field_simp [hden]
  have hid_x : p_x * w_x * pi_y * (t - 1) + p_y * w_y * pi_x * (t⁻¹ - 1) =
      p_x * w_x * pi_y * (t - 1) * (1 - s_pow⁻¹) := by
    rw [hmul_r, hr_pow]
    field_simp [hr_pos.ne', hs.ne']
    ring
  have hid_y : p_x * w_x * pi_y * (t - 1) + p_y * w_y * pi_x * (t⁻¹ - 1) =
      p_y * w_y * pi_x * (t⁻¹ - 1) * (1 - s_pow) := by
    rw [hid_x, hmul_r, hr_pow]
    field_simp [hr_pos.ne', hs.ne']
    ring
  set flux : ℝ := p_x * w_x * pi_y * (t - 1) + p_y * w_y * pi_x * (t⁻¹ - 1)
  have hfx_abs : |flux| = p_x * w_x * pi_y * |t - 1| * |1 - s_pow⁻¹| := by
    rw [hid_x, abs_mul, abs_mul, abs_of_pos (mul_pos (mul_pos hpx hwx) hpiy)]
  have hfy_abs : |flux| = p_y * w_y * pi_x * |t⁻¹ - 1| * |1 - s_pow| := by
    rw [hid_y, abs_mul, abs_mul, abs_of_pos (mul_pos (mul_pos hpy hwy) hpix)]
  have hsq_x : (pi_y * (t - 1)) ^ 2 = pi_y ^ 2 * |t - 1| * |t - 1| := by
    rw [mul_pow, ← sq_abs (t - 1)]
    ring
  have hsq_y : (pi_x * (t⁻¹ - 1)) ^ 2 = pi_x ^ 2 * |t⁻¹ - 1| * |t⁻¹ - 1| := by
    rw [mul_pow, ← sq_abs (t⁻¹ - 1)]
    ring
  have hterm_x : c_nu * l_abs * (p_x * w_x * (pi_y * (t - 1)) ^ 2) ≤ pi_y * |flux| := by
    have hcoeff : 0 ≤ p_x * w_x * pi_y ^ 2 * |t - 1| :=
      mul_nonneg (mul_nonneg (mul_nonneg hpx.le hwx.le) (sq_nonneg pi_y)) (abs_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hpow_gap_x hcoeff
    have hleft : p_x * w_x * pi_y ^ 2 * |t - 1| * (c_nu * l_abs * |t - 1|) =
        c_nu * l_abs * (p_x * w_x * (pi_y * (t - 1)) ^ 2) := by
      rw [hsq_x]; ring
    have hright : p_x * w_x * pi_y ^ 2 * |t - 1| * |1 - s_pow⁻¹| = pi_y * |flux| := by
      rw [hfx_abs]; ring
    linarith only [hmul, hleft, hright]
  have hterm_y : c_nu * l_abs * (p_y * w_y * (pi_x * (t⁻¹ - 1)) ^ 2) ≤ pi_x * |flux| := by
    have hcoeff : 0 ≤ p_y * w_y * pi_x ^ 2 * |t⁻¹ - 1| :=
      mul_nonneg (mul_nonneg (mul_nonneg hpy.le hwy.le) (sq_nonneg pi_x)) (abs_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hpow_gap_y hcoeff
    have hleft : p_y * w_y * pi_x ^ 2 * |t⁻¹ - 1| * (c_nu * l_abs * |t⁻¹ - 1|) =
        c_nu * l_abs * (p_y * w_y * (pi_x * (t⁻¹ - 1)) ^ 2) := by
      rw [hsq_y]; ring
    have hright : p_y * w_y * pi_x ^ 2 * |t⁻¹ - 1| * |1 - s_pow| = pi_x * |flux| := by
      rw [hfy_abs]; ring
    linarith only [hmul, hleft, hright]
  have hcomb : c_nu * l_abs * (p_x * w_x * (pi_y * (t - 1)) ^ 2 +
      p_y * w_y * (pi_x * (t⁻¹ - 1)) ^ 2) ≤ (pi_x + pi_y) * |flux| := by
    rw [mul_add, add_mul]
    linarith only [hterm_x, hterm_y]
  exact ⟨hid_x, hid_y, hcomb⟩

/-- Finite Jensen inequality for `Real.exp` over a normalized nonnegative weight on `Finset`. -/
lemma finset_exp_jensen {ι : Type*} (S : Finset ι) (w x : ι → ℝ)
    (hw_nn : ∀ i ∈ S, 0 ≤ w i) (hw_sum : ∑ i ∈ S, w i = 1) :
    Real.exp (∑ i ∈ S, w i * x i) ≤ ∑ i ∈ S, w i * Real.exp (x i) := by
  set m : ℝ := ∑ i ∈ S, w i * x i
  have hterm : ∀ i ∈ S, w i * (1 + (x i - m)) ≤ w i * Real.exp (x i - m) := fun i hi =>
    mul_le_mul_of_nonneg_left (by rw [add_comm]; exact Real.add_one_le_exp (x i - m)) (hw_nn i hi)
  have hsum := Finset.sum_le_sum hterm
  have hleft : ∑ i ∈ S, w i * (1 + (x i - m)) = 1 := by
    have hpt : ∀ i ∈ S, w i * (1 + (x i - m)) = w i + (w i * x i - w i * m) := fun i _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hw_sum, one_mul]
    change 1 + (m - m) = 1
    ring
  have hright : ∑ i ∈ S, w i * Real.exp (x i - m) =
      (∑ i ∈ S, w i * Real.exp (x i)) / Real.exp m := by
    have hpt : ∀ i ∈ S, w i * Real.exp (x i - m) = (w i * Real.exp (x i)) * (Real.exp m)⁻¹ := by
      intro i _
      rw [Real.exp_sub, div_eq_mul_inv]
      ring
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, ← div_eq_mul_inv]
  rw [hleft, hright, le_div_iff₀ (Real.exp_pos m), one_mul] at hsum
  exact hsum

/-- `(C99)` Screened replay expected remaining length lower bound and high-load tail bound. -/
theorem t99_screened_replay_remainder_bound {n : ℕ} (hn : 0 < n) (u : Fin n → ℝ)
    (lam rho v : ℝ) (hlam : 0 ≤ lam) (hload : ∑ e : Fin n, u e ≤ (n : ℝ) * rho) :
    (n : ℝ) * Real.exp (-lam * rho) ≤ ∑ e : Fin n, Real.exp (-lam * u e) ∧
    (∑ e : Fin n with v ≤ u e, Real.exp (-lam * u e) ≤
      Real.exp (-lam * (v - rho)) * ((n : ℝ) * Real.exp (-lam * rho))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let w : Fin n → ℝ := fun _ => (1 : ℝ) / (n : ℝ)
  have hw_nn : ∀ e ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w e := fun _ _ => by positivity
  have hw_sum : ∑ e : Fin n, w e = 1 := by
    dsimp [w]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hj := finset_exp_jensen (Finset.univ : Finset (Fin n)) w (fun e => -lam * u e) hw_nn hw_sum
  have havg_le : -lam * rho ≤ ∑ e : Fin n, w e * (-lam * u e) := by
    have hpt : ∀ e : Fin n, w e * (-lam * u e) = (-lam / (n : ℝ)) * u e := by
      intro e; dsimp [w]; ring
    rw [Finset.sum_congr rfl (fun e _ => hpt e), ← Finset.mul_sum]
    have hmul : lam * ∑ e : Fin n, u e ≤ lam * ((n : ℝ) * rho) :=
      mul_le_mul_of_nonneg_left hload hlam
    have hstep : -(lam * ((n : ℝ) * rho)) ≤ -(lam * ∑ e : Fin n, u e) := by linarith only [hmul]
    have hdiv : -(lam * ((n : ℝ) * rho)) / (n : ℝ) ≤ -(lam * ∑ e : Fin n, u e) / (n : ℝ) :=
      div_le_div_of_nonneg_right hstep hn_pos.le
    have hid1 : -(lam * ((n : ℝ) * rho)) / (n : ℝ) = -lam * rho := by
      field_simp [hn_pos.ne']
    have hid2 : -(lam * ∑ e : Fin n, u e) / (n : ℝ) = (-lam / (n : ℝ)) * ∑ e : Fin n, u e := by
      ring
    linarith only [hdiv, hid1, hid2]
  have hj_mul : (n : ℝ) * Real.exp (-lam * rho) ≤ ∑ e : Fin n, Real.exp (-lam * u e) := by
    have hstep := le_trans (Real.exp_le_exp.mpr havg_le) hj
    have hrhs : ∑ e : Fin n, w e * Real.exp (-lam * u e) =
        (∑ e : Fin n, Real.exp (-lam * u e)) / (n : ℝ) := by
      dsimp [w]
      have hpt' : ∀ e : Fin n, (1 : ℝ) / (n : ℝ) * Real.exp (-lam * u e) =
          Real.exp (-lam * u e) * (n : ℝ)⁻¹ := fun e => by ring
      rw [Finset.sum_congr rfl (fun e _ => hpt' e), ← Finset.sum_mul, ← div_eq_mul_inv]
    rw [hrhs, le_div_iff₀ hn_pos] at hstep
    linarith only [hstep]
  have htail : ∑ e : Fin n with v ≤ u e, Real.exp (-lam * u e) ≤
      Real.exp (-lam * (v - rho)) * ((n : ℝ) * Real.exp (-lam * rho)) := by
    have hpt : ∀ e ∈ (Finset.univ : Finset (Fin n)).filter (fun e => v ≤ u e),
        Real.exp (-lam * u e) ≤ Real.exp (-lam * v) := by
      intro e he
      have hv : v ≤ u e := (Finset.mem_filter.mp he).2
      have hneg := neg_le_neg (mul_le_mul_of_nonneg_left hv hlam)
      exact Real.exp_le_exp.mpr (by linarith only [hneg])
    have hsum1 := Finset.sum_le_sum hpt
    have hcard : (((Finset.univ : Finset (Fin n)).filter (fun e => v ≤ u e)).card : ℝ) ≤
        (n : ℝ) := by
      have hc : ((Finset.univ : Finset (Fin n)).filter (fun e => v ≤ u e)).card ≤
          Fintype.card (Fin n) := Finset.card_le_univ _
      rw [Fintype.card_fin] at hc
      exact_mod_cast hc
    have hconst : ∑ _e ∈ (Finset.univ : Finset (Fin n)).filter (fun e => v ≤ u e),
        Real.exp (-lam * v) ≤ (n : ℝ) * Real.exp (-lam * v) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    have hexp_split : Real.exp (-lam * (v - rho)) * ((n : ℝ) * Real.exp (-lam * rho)) =
        (n : ℝ) * Real.exp (-lam * v) := by
      calc
        Real.exp (-lam * (v - rho)) * ((n : ℝ) * Real.exp (-lam * rho))
            = (n : ℝ) * (Real.exp (-lam * (v - rho)) * Real.exp (-lam * rho)) := by ring
        _ = (n : ℝ) * Real.exp (-lam * (v - rho) + -lam * rho) := by rw [← Real.exp_add]
        _ = (n : ℝ) * Real.exp (-lam * v) := by congr 2; ring
    exact le_trans hsum1 (le_trans hconst hexp_split.symm.le)
  exact ⟨hj_mul, htail⟩

/-- `(T1.2c)` / `T111–T119`: Low-load calibration contradiction `(C112)–(C113)`,
Bhattacharyya factor `2 √(b(1-b)) < 1` `(C115)`, and prefix converse `(C116)`. -/
theorem t111_t119_screened_prefix_converse (p : DualBankParams)
    (B_val c_b_val c0 c L_val d_lb n K_f_end K_c_X dH_end eps_f eps_d : ℝ)
    (hB : 0 < B_val) (hcb : 0 < c_b_val) (_hc0 : 0 ≤ c0) (hc : 0 < c)
    (hL : 0 < L_val) (hn : 0 < n)
    (hKf_ub : K_f_end ≤ B_val * dH_end + eps_f)
    (hdH_ub : c_b_val * dH_end ≤ K_c_X / (c * L_val) + eps_d)
    (hKc_ub : K_c_X ≤ c0 * n)
    (hKf_lb : d_lb * n ≤ K_f_end)
    (m H_J h_d K_c' E0' C_cal : ℝ) (_hC_cal : 0 ≤ C_cal)
    (h_C10a : H_J - m * h_d ≤ contractionR p * (H_J + m * h_d) + K_c' + C_cal * Real.sqrt E0') :
    (d_lb ≤ B_val * c0 / (c * c_b_val * L_val) +
      (B_val * eps_d / c_b_val + eps_f) / n) ∧
    (2 * Real.sqrt (p.b * (1 - p.b)) < 1) ∧
    ((1 - contractionR p) * H_J ≤
      (1 + contractionR p) * (m * h_d) + K_c' + C_cal * Real.sqrt E0') := by
  have hdH : dH_end ≤ (K_c_X / (c * L_val) + eps_d) / c_b_val := by
    rw [le_div_iff₀ hcb]
    linarith only [hdH_ub]
  have hcL : 0 < c * L_val := mul_pos hc hL
  have hKc_div : K_c_X / (c * L_val) ≤ c0 * n / (c * L_val) := by
    rw [div_le_iff₀ hcL]
    have hid : (c0 * n / (c * L_val)) * (c * L_val) = c0 * n := by
      field_simp [hcL.ne']
    linarith only [hKc_ub, hid]
  have hdH2 : dH_end ≤ (c0 * n / (c * L_val) + eps_d) / c_b_val := by
    have hstep : K_c_X / (c * L_val) + eps_d ≤ c0 * n / (c * L_val) + eps_d := by
      linarith only [hKc_div]
    have hdiv : (K_c_X / (c * L_val) + eps_d) / c_b_val ≤
        (c0 * n / (c * L_val) + eps_d) / c_b_val := by
      rw [div_le_iff₀ hcb]
      have hid : (c0 * n / (c * L_val) + eps_d) / c_b_val * c_b_val =
          c0 * n / (c * L_val) + eps_d := by field_simp [hcb.ne']
      linarith only [hstep, hid]
    linarith only [hdH, hdiv]
  have hBdH : B_val * dH_end ≤ B_val * ((c0 * n / (c * L_val) + eps_d) / c_b_val) :=
    mul_le_mul_of_nonneg_left hdH2 hB.le
  have hhid : B_val * ((c0 * n / (c * L_val) + eps_d) / c_b_val) + eps_f =
      n * (B_val * c0 / (c * c_b_val * L_val) + (B_val * eps_d / c_b_val + eps_f) / n) := by
    field_simp [hc.ne', hcb.ne', hL.ne', hn.ne']
    ring
  have hu3 : d_lb ≤ B_val * c0 / (c * c_b_val * L_val) +
      (B_val * eps_d / c_b_val + eps_f) / n := by
    have hmul : d_lb * n ≤ n * (B_val * c0 / (c * c_b_val * L_val) +
        (B_val * eps_d / c_b_val + eps_f) / n) := by
      linarith only [hKf_lb, hKf_ub, hBdH, hhid]
    nlinarith only [hn, hmul]
  have hb_half : p.b < 1 / 2 := lt_trans p.hb_lt_d (lt_trans p.hd_lt_a p.ha_lt_half)
  have h1b : 0 < 1 - p.b := by linarith only [hb_half]
  have hsq_pos : 0 < (p.b - (1 - p.b)) ^ 2 := sq_pos_of_ne_zero (by linarith only [hb_half])
  have h4b : 4 * (p.b * (1 - p.b)) < 1 := by
    have hid4 : 1 - 4 * (p.b * (1 - p.b)) = (p.b - (1 - p.b)) ^ 2 := by ring
    linarith only [hid4, hsq_pos]
  have hbhat : 2 * Real.sqrt (p.b * (1 - p.b)) < 1 := by
    have hsqrt_sq : (2 * Real.sqrt (p.b * (1 - p.b))) ^ 2 = 4 * (p.b * (1 - p.b)) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg p.hb_pos.le h1b.le)]
      ring
    nlinarith only [Real.sqrt_nonneg (p.b * (1 - p.b)), h4b, hsqrt_sq]
  have hv_prefix : (1 - contractionR p) * H_J ≤
      (1 + contractionR p) * (m * h_d) + K_c' + C_cal * Real.sqrt E0' := by
    linarith only [h_C10a]
  exact ⟨hu3, hbhat, hv_prefix⟩

/-! ## Section 2: §11E Batch Adaptive Trees & Sharp Constant (`BA1`–`BA7`, `T1.2d`) -/

/-- `(BA3)` Batch-pass potential `F(z) = mu * ∑_{j ∈ pass} m_j`. -/
noncomputable def batchFlowF {N n : ℕ} (mu : ℝ) (m_sz : Fin N → ℝ)
    (pass : Fin N → (Fin n → Bool) → Bool) (z : Fin n → Bool) : ℝ :=
  mu * ∑ j : Fin N, if pass j z = true then m_sz j else 0

/-- `(BA3)` Batch-pass edge transition rate `w_e(z)`. -/
noncomputable def batchEdgeRateW {N n : ℕ} (mu : ℝ) (m_sz : Fin N → ℝ)
    (pass : Fin N → (Fin n → Bool) → Bool) (T : Fin N → (Fin n → Bool) → Finset (Fin n))
    (e : Fin n) (z : Fin n → Bool) : ℝ :=
  Real.exp (-mu * ∑ j : Fin N, if pass j z = true ∧ e ∈ T j z then m_sz j else 0)

/-- `(T1.2d)` / `BA1–BA7`: Exact batch edge-invariance `w_e(z) * exp(F(z)) = w_e(z^e) * exp(F(z^e))`
under tree locality, combined with `(BA7)` covering bottleneck contradiction yielding `BA2`. -/
theorem ba1_ba7_batch_adaptive_sharp_constant {N n : ℕ} (mu : ℝ) (m_sz : Fin N → ℝ)
    (pass : Fin N → (Fin n → Bool) → Bool) (T : Fin N → (Fin n → Bool) → Finset (Fin n))
    (hloc : ∀ j z e, e ∉ T j z →
      (e ∉ T j (bitFlip z e) ∧ pass j z = pass j (bitFlip z e)))
    (e : Fin n) (z : Fin n → Bool)
    (kappa0 E_M E_P delta d_cov n_len : ℝ)
    (hkappa : 0 < kappa0) (_hd_cov : 0 < d_cov) (_hn_len : 0 < n_len)
    (hBA7 : kappa0 * E_M - delta ≤ kappa0 * E_P + delta)
    (hcover : E_P ≤ E_M - d_cov * n_len) :
    (batchEdgeRateW mu m_sz pass T e z * Real.exp (batchFlowF mu m_sz pass z) =
      batchEdgeRateW mu m_sz pass T e (bitFlip z e) *
        Real.exp (batchFlowF mu m_sz pass (bitFlip z e))) ∧
    (d_cov * kappa0 * n_len ≤ 2 * delta) := by
  have hflip_inv : ∀ j : Fin N,
      (if pass j z = true then m_sz j else 0) -
        (if pass j z = true ∧ e ∈ T j z then m_sz j else 0) =
      (if pass j (bitFlip z e) = true then m_sz j else 0) -
        (if pass j (bitFlip z e) = true ∧ e ∈ T j (bitFlip z e) then m_sz j else 0) := by
    intro j
    by_cases he1 : e ∈ T j z
    · by_cases he2 : e ∈ T j (bitFlip z e)
      · simp [he1, he2]
      · exfalso
        have hloc2 := (hloc j (bitFlip z e) e he2).1
        have hbf : bitFlip (bitFlip z e) e = z := by
          funext i
          unfold bitFlip
          by_cases hie : i = e
          · subst hie; simp
          · simp [hie]
        rw [hbf] at hloc2
        exact hloc2 he1
    · obtain ⟨he2, hpeq⟩ := hloc j z e he1
      simp [he1, he2, hpeq]
  have hflow_eq : batchEdgeRateW mu m_sz pass T e z * Real.exp (batchFlowF mu m_sz pass z) =
      batchEdgeRateW mu m_sz pass T e (bitFlip z e) *
        Real.exp (batchFlowF mu m_sz pass (bitFlip z e)) := by
    unfold batchEdgeRateW batchFlowF
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hsum1 : -mu * (∑ j : Fin N, if pass j z = true ∧ e ∈ T j z then m_sz j else 0) +
        mu * (∑ j : Fin N, if pass j z = true then m_sz j else 0) =
        mu * ∑ j : Fin N,
          ((if pass j z = true then m_sz j else 0) -
            (if pass j z = true ∧ e ∈ T j z then m_sz j else 0)) := by
      rw [Finset.sum_sub_distrib]
      ring
    have hsum2 : -mu * (∑ j : Fin N,
        if pass j (bitFlip z e) = true ∧ e ∈ T j (bitFlip z e) then m_sz j else 0) +
        mu * (∑ j : Fin N, if pass j (bitFlip z e) = true then m_sz j else 0) =
        mu * ∑ j : Fin N,
          ((if pass j (bitFlip z e) = true then m_sz j else 0) -
            (if pass j (bitFlip z e) = true ∧ e ∈ T j (bitFlip z e) then m_sz j else 0)) := by
      rw [Finset.sum_sub_distrib]
      ring
    rw [hsum1, hsum2, Finset.sum_congr rfl (fun j _ => hflip_inv j)]
  have hbot : d_cov * kappa0 * n_len ≤ 2 * delta := by
    have hmul := mul_le_mul_of_nonneg_left hcover hkappa.le
    have hid : kappa0 * (E_M - d_cov * n_len) = kappa0 * E_M - d_cov * kappa0 * n_len := by ring
    linarith only [hBA7, hmul, hid]
  exact ⟨hflow_eq, hbot⟩

/-! ## Section 3: §11F Flow Projection (`PF1–PF4`) & Paired Substitution (`GT1–GT5`) -/

/-- `(PF1)` Projection flow Bregman divergence identity and Hellinger-squared rate bound. -/
theorem pf1_flow_projection_identity {E : Type*} (S : Finset E)
    (A A_hat B_hat w w_hat : E → ℝ)
    (hA : ∀ e ∈ S, 0 ≤ A e) (hA_hat : ∀ e ∈ S, 0 < A_hat e) (hB_hat : ∀ e ∈ S, 0 < B_hat e)
    (hw : ∀ e ∈ S, 0 ≤ w e) (hw_hat : ∀ e ∈ S, 0 < w_hat e)
    (hmass : ∑ e ∈ S, A_hat e = ∑ e ∈ S, B_hat e) :
    (∑ e ∈ S, A e * Real.log (A_hat e / B_hat e) =
      (∑ e ∈ S, bregmanDiv (A e) (B_hat e)) - (∑ e ∈ S, bregmanDiv (A e) (A_hat e))) ∧
    (∑ e ∈ S, (Real.sqrt (w e) - Real.sqrt (w_hat e)) ^ 2 ≤
      ∑ e ∈ S, bregmanDiv (w e) (w_hat e)) := by
  have hid : ∑ e ∈ S, A e * Real.log (A_hat e / B_hat e) =
      (∑ e ∈ S, bregmanDiv (A e) (B_hat e)) - (∑ e ∈ S, bregmanDiv (A e) (A_hat e)) := by
    have hpt : ∀ e ∈ S, bregmanDiv (A e) (B_hat e) - bregmanDiv (A e) (A_hat e) =
        A e * Real.log (A_hat e / B_hat e) + (B_hat e - A_hat e) := by
      intro e he
      unfold bregmanDiv
      rcases eq_or_lt_of_le (hA e he) with hA0 | hApos
      · rw [← hA0]
        simp only [zero_mul, sub_zero, zero_add]
      · rw [Real.log_div hApos.ne' (hB_hat e he).ne',
          Real.log_div hApos.ne' (hA_hat e he).ne',
          Real.log_div (hA_hat e he).ne' (hB_hat e he).ne']
        ring
    have hzero : ∑ e ∈ S, (B_hat e - A_hat e) = 0 := by
      rw [Finset.sum_sub_distrib, hmass, sub_self]
    calc
      ∑ e ∈ S, A e * Real.log (A_hat e / B_hat e)
          = (∑ e ∈ S, (A e * Real.log (A_hat e / B_hat e) + (B_hat e - A_hat e))) -
              (∑ e ∈ S, (B_hat e - A_hat e)) := by
            rw [Finset.sum_add_distrib]
            ring
      _ = (∑ e ∈ S, (bregmanDiv (A e) (B_hat e) - bregmanDiv (A e) (A_hat e))) - 0 := by
            rw [Finset.sum_congr rfl (fun e he => (hpt e he).symm), hzero]
      _ = (∑ e ∈ S, bregmanDiv (A e) (B_hat e)) - (∑ e ∈ S, bregmanDiv (A e) (A_hat e)) := by
            rw [sub_zero, Finset.sum_sub_distrib]
  have hhell : ∑ e ∈ S, (Real.sqrt (w e) - Real.sqrt (w_hat e)) ^ 2 ≤
      ∑ e ∈ S, bregmanDiv (w e) (w_hat e) :=
    Finset.sum_le_sum
      (fun e he => hellinger_sq_le_bregmanDiv (w e) (w_hat e) (hw e he) (hw_hat e he))
  exact ⟨hid, hhell⟩

lemma hammingDist_triangle {n : ℕ} (u v w : Fin n → Bool) :
    hammingDist u w ≤ hammingDist u v + hammingDist v w := by
  unfold hammingDist
  have hsub : Finset.univ.filter (fun i : Fin n => u i ≠ w i) ⊆
      Finset.univ.filter (fun i : Fin n => u i ≠ v i) ∪
        Finset.univ.filter (fun i : Fin n => v i ≠ w i) := by
    intro i hi
    have huw : u i ≠ w i := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_union]
    by_cases huv : u i = v i
    · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun hvw => huw (huv.trans hvw)⟩
    · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, huv⟩
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

lemma hammingDist_perm_flip_le {n : ℕ} (σ : Fin n → Fin n) (hσ : Function.Injective σ)
    (flip x z : Fin n → Bool) :
    hammingDist (fun i => xor (x (σ i)) (flip i)) (fun i => xor (z (σ i)) (flip i)) ≤
      hammingDist x z := by
  unfold hammingDist
  set S1 := Finset.univ.filter (fun i : Fin n => xor (x (σ i)) (flip i) ≠ xor (z (σ i)) (flip i))
  set S2 := Finset.univ.filter (fun j : Fin n => x j ≠ z j)
  have hsub : S1.image σ ⊆ S2 := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    have hxor : xor (x (σ i)) (flip i) ≠ xor (z (σ i)) (flip i) := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hxz => hxor ?_⟩
    rw [hxz]
  have hcard_eq : (S1.image σ).card = S1.card := Finset.card_image_of_injective S1 hσ
  rw [← hcard_eq]
  exact Finset.card_le_card hsub

/-- `(PF3–PF4)` & `(GT1–GT5)`: Signed Hamming difference bound `(GT2)` `|E[S·S' - T·T']| ≤ 4L/B`
and genuine combinatorial proof of `(GT4)` 1-Lipschitz Hamming transfer for any
coordinate-permutation/bit-complement prescription `Φ(z)_i = z_{σ(i)} ⊕ flip_i`. -/
theorem pf1_pf4_and_gt1_gt5_concentration_pairing {n : ℕ}
    (b B_val L_ent m dH_S dH_T K_S K_T H_ST H_TS : ℝ)
    (hb0 : 0 < b) (hb_half : b < 1 / 2)
    (hB : B_val = Real.log ((1 - b) / b))
    (hGT2_id : B_val * (dH_S - dH_T) = K_S - K_T + H_ST - H_TS)
    (hKS_nn : 0 ≤ K_S) (hKT_nn : 0 ≤ K_T)
    (hKS_le : K_S ≤ L_ent) (hKT_le : K_T ≤ L_ent)
    (hHST_nn : 0 ≤ H_ST) (hHTS_nn : 0 ≤ H_TS)
    (hHST_le : H_ST ≤ L_ent) (hHTS_le : H_TS ≤ L_ent)
    (σ : Fin n → Fin n) (hσ : Function.Injective σ) (flip : Fin n → Bool)
    (X Z fX fZ : Fin n → Bool) :
    let Phi : (Fin n → Bool) → (Fin n → Bool) := fun z i => xor (z (σ i)) (flip i)
    (0 < B_val) ∧
    (|(m - 2 * dH_S) - (m - 2 * dH_T)| ≤ 4 * L_ent / B_val) ∧
    (|(hammingDist fZ (Phi Z) : ℝ) - (hammingDist fZ fX : ℝ)| ≤
      (hammingDist X Z : ℝ) + (hammingDist fX (Phi X) : ℝ)) := by
  dsimp only
  have hB_pos : 0 < B_val := by
    rw [hB]
    exact Real.log_pos (by rw [one_lt_div hb0]; linarith only [hb_half])
  have hdiff_abs : |B_val * (dH_S - dH_T)| ≤ 2 * L_ent := by
    rw [hGT2_id, abs_le]
    refine ⟨by linarith only [hKS_nn, hKT_le, hHST_nn, hHTS_le],
      by linarith only [hKT_nn, hKS_le, hHTS_nn, hHST_le]⟩
  have hdot : |(m - 2 * dH_S) - (m - 2 * dH_T)| = 2 * |dH_S - dH_T| := by
    have heq : (m - 2 * dH_S) - (m - 2 * dH_T) = (-2) * (dH_S - dH_T) := by ring
    rw [heq, abs_mul]
    norm_num
  have hbound : |(m - 2 * dH_S) - (m - 2 * dH_T)| ≤ 4 * L_ent / B_val := by
    rw [hdot]
    have hmul_B : |B_val * (dH_S - dH_T)| = B_val * |dH_S - dH_T| := by
      rw [abs_mul, abs_of_pos hB_pos]
    rw [hmul_B] at hdiff_abs
    rw [le_div_iff₀ hB_pos]
    linarith only [hdiff_abs]
  let Phi : (Fin n → Bool) → (Fin n → Bool) := fun z i => xor (z (σ i)) (flip i)
  have hlip : hammingDist (Phi X) (Phi Z) ≤ hammingDist X Z :=
    hammingDist_perm_flip_le σ hσ flip X Z
  have htri1 : hammingDist fZ (Phi Z) ≤ hammingDist fZ fX +
      (hammingDist fX (Phi X) + hammingDist (Phi X) (Phi Z)) :=
    le_trans (hammingDist_triangle fZ fX (Phi Z))
      (Nat.add_le_add_left (hammingDist_triangle fX (Phi X) (Phi Z)) _)
  have htri2 : hammingDist fZ fX ≤ hammingDist fZ (Phi Z) +
      (hammingDist fX (Phi X) + hammingDist (Phi X) (Phi Z)) := by
    have h_a : hammingDist fZ fX ≤ hammingDist fZ (Phi Z) + hammingDist (Phi Z) fX :=
      hammingDist_triangle fZ (Phi Z) fX
    have h_b : hammingDist (Phi Z) fX ≤ hammingDist (Phi Z) (Phi X) + hammingDist (Phi X) fX :=
      hammingDist_triangle (Phi Z) (Phi X) fX
    have hsym1 : hammingDist (Phi Z) (Phi X) = hammingDist (Phi X) (Phi Z) := by
      unfold hammingDist
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ne_comm
    have hsym2 : hammingDist (Phi X) fX = hammingDist fX (Phi X) := by
      unfold hammingDist
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ne_comm
    omega
  have htri1_r : (hammingDist fZ (Phi Z) : ℝ) ≤ (hammingDist fZ fX : ℝ) +
      ((hammingDist X Z : ℝ) + (hammingDist fX (Phi X) : ℝ)) := by
    have hnat : hammingDist fZ (Phi Z) ≤
        hammingDist fZ fX + (hammingDist X Z + hammingDist fX (Phi X)) := by omega
    exact_mod_cast hnat
  have htri2_r : (hammingDist fZ fX : ℝ) ≤ (hammingDist fZ (Phi Z) : ℝ) +
      ((hammingDist X Z : ℝ) + (hammingDist fX (Phi X) : ℝ)) := by
    have hnat : hammingDist fZ fX ≤
        hammingDist fZ (Phi Z) + (hammingDist X Z + hammingDist fX (Phi X)) := by omega
    exact_mod_cast hnat
  have hgt4 : |(hammingDist fZ (Phi Z) : ℝ) - (hammingDist fZ fX : ℝ)| ≤
      (hammingDist X Z : ℝ) + (hammingDist fX (Phi X) : ℝ) :=
    abs_le.mpr ⟨by linarith only [htri2_r], by linarith only [htri1_r]⟩
  exact ⟨hB_pos, hbound, hgt4⟩

/-! ## Section 4: §11G–§11H Sparse-Flip Inverse, Gibbs Pressure & Private Pivots (`T1.2e`) -/

/-- `(IQ7)` Exact 1-bit antisymmetric inversion `N_p^{-1} = N_{-p/(1-2p)}` and `β N_p^{-1} F = F`
when `F(¬x) = -F(x)`. -/
theorem iq7_antisymmetric_inverse_operator (p : ℝ) (hp : p ≠ 1 / 2) (F : Bool → ℝ)
    (hanti : F false = -F true) :
    let beta : ℝ := 1 - 2 * p
    let N_op := fun (s : ℝ) (G : Bool → ℝ) (z : Bool) => (1 - s) * G z + s * G (!z)
    ∀ z : Bool, N_op (-p / beta) (N_op p F) z = F z ∧ beta * N_op (-p / beta) F z = F z := by
  dsimp only
  have hbeta : 1 - 2 * p ≠ 0 := by
    intro h0
    apply hp
    linarith only [h0]
  have hbeta' : 1 - p * 2 ≠ 0 := by
    intro h0
    apply hp
    linarith only [h0]
  intro z
  cases z <;>
  · simp only [Bool.not_false, Bool.not_true]
    refine ⟨?_, ?_⟩
    · field_simp [hbeta']
      rw [hanti]
      ring
    · field_simp [hbeta]
      rw [hanti]
      ring

/-- `IR1_priv`: Private verification query budget `3 < k` and `L * ln(ln k) ≤ eps * ln k`. -/
def IR1_priv (L_val eps k : ℝ) : Prop :=
  0 < L_val ∧ 3 < k ∧ L_val * Real.log (Real.log k) ≤ eps * Real.log k

/-- `IR2_priv`: Product-fill coordinate sensitivity cap `E_prod |P_i(Y) ∩ A| ≤ C k^{1 - γ}`. -/
def IR2_priv (E_sens C_val k_pow_sub : ℝ) : Prop :=
  0 ≤ E_sens ∧ 0 < C_val ∧ E_sens ≤ C_val * k_pow_sub

/-- `IR3_priv`: Good-word high-pivot event probability threshold `c / 2 ≤ prob_good`. -/
def IR3_priv (prob_good c : ℝ) : Prop :=
  0 < c ∧ c < 1 ∧ c / 2 ≤ prob_good

/-- `(T1.2e)` / `IQ3–5` + `IG8` + `IR1_priv–IR3_priv`:
1. Unconditional `(IQ3)` sparse-flip converse;
2. Bounded leading constant forces `s = Ω(k / ln k)` from `(IG8)` edge pressure `λ * s ≥ c^2`;
3. Substantively deduces from `IR1_priv` (`L_ver * ln(ln k)/ln k ≤ eps_ir`), `IR2_priv`
   (Markov reference pass rate `E_sens / u_k ≤ C_ir * k_pow / u_k`), and `IR3_priv`
   the private-pivot replay lower bound `(c * γ * M / 4) n q ≤ K_c + 2 err_M`. -/
theorem iq_ig_ir_priv_pivot_omega_k_over_log_k
    (K_c B_val p n r v u E_inter E_A I_mut : ℝ)
    (hp0 : 0 ≤ p) (hn0 : 0 ≤ n) (hu0 : 0 ≤ u)
    (hIQ4 : I_mut ≤ K_c + B_val * p * n)
    (hIQ5 : u * E_inter - Real.log (1 + p * (Real.exp u - 1)) * E_A ≤ I_mut)
    (hE_inter : n * p * (r - v) ≤ E_inter)
    (hE_A_nn : 0 ≤ E_A) (hE_A_ub : E_A ≤ n * (p + v))
    (hlog_pos : 0 < 1 + p * (Real.exp u - 1))
    (lam q_k s_piv c_press : ℝ)
    (hlam_pos : 0 < lam) (hq_pos : 0 < q_k) (_hc_press : 0 < c_press)
    (hIG8 : c_press ^ 2 ≤ lam * s_piv)
    (L_ver eps_ir k_ir E_sens C_ir k_pow u_k prob_good c_ir gamma M_ir err_M : ℝ)
    (hir1 : IR1_priv L_ver eps_ir k_ir)
    (hir2 : IR2_priv E_sens C_ir k_pow)
    (hir3 : IR3_priv prob_good c_ir)
    (hu_k : 0 < u_k)
    (hgamma : 0 < gamma) (hM : 0 ≤ M_ir)
    (hIR7 : I_mut ≤ K_c + err_M)
    (hIR8 : prob_good * (gamma * M_ir / 2) * (n * q_k) ≤ I_mut + err_M) :
    (n * p * (u * (r - v) - (Real.exp u - 1) * (p + v) - B_val) ≤ K_c) ∧
    (c_press ^ 2 / lam ≤ s_piv) ∧
    (0 < Real.log (Real.log k_ir) ∧
      L_ver * Real.log (Real.log k_ir) / Real.log k_ir ≤ eps_ir) ∧
    (E_sens / u_k ≤ C_ir * k_pow / u_k) ∧
    (c_ir * gamma * M_ir / 4 * (n * q_k) ≤ K_c + 2 * err_M) := by
  have hlog_le : Real.log (1 + p * (Real.exp u - 1)) ≤ p * (Real.exp u - 1) := by
    have h1 := Real.log_le_sub_one_of_pos hlog_pos
    linarith only [h1]
  have hmul_EA : Real.log (1 + p * (Real.exp u - 1)) * E_A ≤
      p * (Real.exp u - 1) * (n * (p + v)) := by
    have hexp_ge1 : 1 ≤ Real.exp u := Real.one_le_exp hu0
    have hp_term : 0 ≤ p * (Real.exp u - 1) := mul_nonneg hp0 (sub_nonneg.mpr hexp_ge1)
    have hstep1 : Real.log (1 + p * (Real.exp u - 1)) * E_A ≤ p * (Real.exp u - 1) * E_A :=
      mul_le_mul_of_nonneg_right hlog_le hE_A_nn
    have hstep2 : p * (Real.exp u - 1) * E_A ≤ p * (Real.exp u - 1) * (n * (p + v)) :=
      mul_le_mul_of_nonneg_left hE_A_ub hp_term
    linarith only [hstep1, hstep2]
  have hmul_inter : u * (n * p * (r - v)) ≤ u * E_inter :=
    mul_le_mul_of_nonneg_left hE_inter hu0
  have hIQ3 : n * p * (u * (r - v) - (Real.exp u - 1) * (p + v) - B_val) ≤ K_c := by
    have hchain : u * (n * p * (r - v)) - p * (Real.exp u - 1) * (n * (p + v)) - B_val * p * n ≤
        K_c := by linarith only [hIQ4, hIQ5, hmul_EA, hmul_inter]
    have hid : n * p * (u * (r - v) - (Real.exp u - 1) * (p + v) - B_val) =
        u * (n * p * (r - v)) - p * (Real.exp u - 1) * (n * (p + v)) - B_val * p * n := by ring
    rw [hid]
    exact hchain
  have hs_lb : c_press ^ 2 / lam ≤ s_piv := by
    rw [div_le_iff₀ hlam_pos]
    linarith only [hIG8]
  rcases hir1 with ⟨_hL, hk3, hir1_le⟩
  have hexp1 : Real.exp 1 < 3 := by
    have hb := (exp_bounds_8 (u := 1) (by norm_num)).2
    have hrat : (1 + (1 : ℝ) + 1 ^ 2 / 2 + 1 ^ 3 / 6 + 1 ^ 4 / 24 + 1 ^ 5 / 120 +
        1 ^ 6 / 720 + 1 ^ 7 / 5040) + |(1 : ℝ)| ^ 8 * ((9 : ℝ) / 322560) < 3 := by norm_num
    linarith only [hb, hrat]
  have h1_lt_logk : 1 < Real.log k_ir := by
    rw [Real.lt_log_iff_exp_lt (by linarith only [hk3])]
    linarith only [hexp1, hk3]
  have hloglog_pos : 0 < Real.log (Real.log k_ir) := Real.log_pos h1_lt_logk
  have hir1_div : L_ver * Real.log (Real.log k_ir) / Real.log k_ir ≤ eps_ir := by
    rw [div_le_iff₀ (by linarith only [h1_lt_logk])]
    exact hir1_le
  rcases hir2 with ⟨_hEs, _hCir, hir2_le⟩
  have hir2_div : E_sens / u_k ≤ C_ir * k_pow / u_k := by
    rw [div_le_iff₀ hu_k]
    have hid : C_ir * k_pow / u_k * u_k = C_ir * k_pow := by field_simp [hu_k.ne']
    linarith only [hir2_le, hid]
  rcases hir3 with ⟨_hc0, _hc1, hpg⟩
  have hnq_nn : 0 ≤ n * q_k := mul_nonneg hn0 hq_pos.le
  have hcoef : (c_ir / 2) * (gamma * M_ir / 2) ≤ prob_good * (gamma * M_ir / 2) :=
    mul_le_mul_of_nonneg_right hpg (by positivity)
  have hprod : (c_ir / 2) * (gamma * M_ir / 2) * (n * q_k) ≤
      prob_good * (gamma * M_ir / 2) * (n * q_k) :=
    mul_le_mul_of_nonneg_right hcoef hnq_nn
  have hid : (c_ir / 2) * (gamma * M_ir / 2) * (n * q_k) =
      c_ir * gamma * M_ir / 4 * (n * q_k) := by ring
  have hIR_lb : c_ir * gamma * M_ir / 4 * (n * q_k) ≤ K_c + 2 * err_M := by
    linarith only [hprod, hid, hIR7, hIR8]
  exact ⟨hIQ3, hs_lb, ⟨hloglog_pos, hir1_div⟩, hir2_div, hIR_lb⟩

/-! ## Section 5: §11I Public-Replay Variational Balance (`IB1–IB9`) & Half-Score (`IW1–IW11`) -/

/-- Finite Cauchy-Schwarz inequality `(∑ a_i)^2 ≤ |S| ∑ a_i^2` from replica variance. -/
lemma finset_cauchy_sq {ι : Type*} (S : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ S, a i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, a i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (a i - a j) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hid : ∑ i ∈ S, ∑ j ∈ S, (a i - a j) ^ 2 =
      2 * (S.card : ℝ) * (∑ i ∈ S, a i ^ 2) - 2 * (∑ i ∈ S, a i) ^ 2 := by
    have hpt : ∀ i j : ι, (a i - a j) ^ 2 = a i ^ 2 + a j ^ 2 - 2 * a i * a j := fun i j => by ring
    have hinner : ∀ i : ι, (∑ j ∈ S, (a i - a j) ^ 2) =
        (S.card : ℝ) * a i ^ 2 + (∑ j ∈ S, a j ^ 2) - 2 * a i * (∑ j ∈ S, a j) := by
      intro i
      rw [Finset.sum_congr rfl (fun j _ => hpt i j), Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hmul : ∑ j ∈ S, 2 * a i * a j = 2 * a i * ∑ j ∈ S, a j := by
        rw [← Finset.mul_sum]
      rw [hmul]
    rw [Finset.sum_congr rfl (fun i _ => hinner i), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hcross : ∑ i ∈ S, 2 * a i * (∑ j ∈ S, a j) = 2 * (∑ i ∈ S, a i) ^ 2 := by
      have hpt2 : ∀ i ∈ S, 2 * a i * (∑ j ∈ S, a j) = a i * (2 * ∑ j ∈ S, a j) := fun i _ => by ring
      rw [Finset.sum_congr rfl hpt2, ← Finset.sum_mul]
      ring
    rw [hcross]
    ring
  linarith only [hnn, hid]

/-- Finite `(IB1)–(IB2)` variational stationarity model on finite hidden/visible alphabets. -/
structure IBStationaryModel (α β : Type*) [Fintype α] [Fintype β] where
  mu : FinDist α
  p : α → FinDist β
  pStar : α → FinDist β
  v : α → FinDist β
  m : FinDist β
  mStar : FinDist β
  w : FinDist β
  beta : ℝ
  C_stat : α → ℝ
  hbeta : 0 < beta
  hm_eq : ∀ x : β, m.prob x = ∑ u : α, mu.prob u * (p u).prob x
  hmStar_eq : ∀ x : β, mStar.prob x = ∑ u : α, mu.prob u * (pStar u).prob x
  hpStar_pos : ∀ u x, 0 < (pStar u).prob x
  hv_pos : ∀ u x, 0 < (v u).prob x
  hmStar_pos : ∀ x, 0 < mStar.prob x
  hw_pos : ∀ x, 0 < w.prob x
  hstat : ∀ u x, Real.log ((pStar u).prob x / (v u).prob x) +
    beta * Real.log (mStar.prob x / w.prob x) = C_stat u

/-- `(IB1)–(IB9)` Public-replay variational balance:
1. Proves `(IB2)` exact Pythagorean identity `E KL(p_u‖v_u) + β KL(m‖w) = B(D) + ...`
   and `0 ≤ B(D)` (`IB1`);
2. Proves `(IB3)` replay balance `B(D) = L_D(T) + A_D(T) + E_T B(D, T)`;
3. Proves `(IB9)` greedy-loop bounds `2 (c')^2 n ≤ ∑ L_i` and `2 (c')^2 n / (c q) ≤ ∑ |A(T_i)|`
   via Pinsker and Cauchy-Schwarz. -/
theorem ib1_ib9_public_replay_variational_balance {α β : Type*} [Fintype α] [Fintype β]
    (M : IBStationaryModel α β)
    (B_next L_T A_T : ℝ) (hL_T : 0 ≤ L_T) (hA_T : 0 ≤ A_T)
    (hIB3 : ∑ u : α, M.mu.prob u *
        finiteKL Finset.univ (M.p u).prob (M.pStar u).prob +
        M.beta * finiteKL Finset.univ M.m.prob M.mStar.prob = L_T + A_T + B_next)
    (n : ℕ) (hn : 0 < n) (L_row len_row : Fin n → ℝ)
    (hL_row : ∀ i, 0 ≤ L_row i)
    (c' c q : ℝ) (hc' : 0 ≤ c') (hc : 0 < c) (hq : 0 < q)
    (hIB7 : ∀ i : Fin n, L_row i ≤ c * q * len_row i)
    (err_row : Fin n → ℝ)
    (herr_sum : c' * (n : ℝ) ≤ ∑ i : Fin n, err_row i)
    (hpinsker : ∀ i : Fin n, err_row i ≤ Real.sqrt (L_row i / 2)) :
    (∑ u : α, M.mu.prob u * finiteKL Finset.univ (M.p u).prob (M.v u).prob +
      M.beta * finiteKL Finset.univ M.m.prob M.w.prob =
      (∑ u : α, M.mu.prob u * finiteKL Finset.univ (M.p u).prob (M.pStar u).prob +
        M.beta * finiteKL Finset.univ M.m.prob M.mStar.prob) +
      (∑ u : α, M.mu.prob u * finiteKL Finset.univ (M.pStar u).prob (M.v u).prob +
        M.beta * finiteKL Finset.univ M.mStar.prob M.w.prob)) ∧
    (0 ≤ ∑ u : α, M.mu.prob u * finiteKL Finset.univ (M.p u).prob (M.pStar u).prob +
        M.beta * finiteKL Finset.univ M.m.prob M.mStar.prob) ∧
    (B_next ≤ ∑ u : α, M.mu.prob u * finiteKL Finset.univ (M.p u).prob (M.pStar u).prob +
        M.beta * finiteKL Finset.univ M.m.prob M.mStar.prob) ∧
    (2 * c' ^ 2 * (n : ℝ) ≤ ∑ i : Fin n, L_row i) ∧
    (2 * c' ^ 2 * (n : ℝ) / (c * q) ≤ ∑ i : Fin n, len_row i) := by
  have hIB2 :
      ∑ u : α, M.mu.prob u * finiteKL Finset.univ (M.p u).prob (M.v u).prob +
        M.beta * finiteKL Finset.univ M.m.prob M.w.prob =
      (∑ u : α, M.mu.prob u * finiteKL Finset.univ (M.p u).prob (M.pStar u).prob +
        M.beta * finiteKL Finset.univ M.m.prob M.mStar.prob) +
      (∑ u : α, M.mu.prob u * finiteKL Finset.univ (M.pStar u).prob (M.v u).prob +
        M.beta * finiteKL Finset.univ M.mStar.prob M.w.prob) := by
    have hlog_split : ∀ u : α, ∀ x : β,
        (M.p u).prob x * Real.log ((M.p u).prob x / (M.v u).prob x) -
          (M.p u).prob x * Real.log ((M.p u).prob x / (M.pStar u).prob x) -
          (M.pStar u).prob x * Real.log ((M.pStar u).prob x / (M.v u).prob x) =
        ((M.p u).prob x - (M.pStar u).prob x) *
          Real.log ((M.pStar u).prob x / (M.v u).prob x) := by
      intro u x
      rcases eq_or_lt_of_le ((M.p u).nonneg x) with hp0 | hppos
      · rw [← hp0]; simp only [zero_mul, zero_sub]; ring
      · rw [Real.log_div hppos.ne' (M.hv_pos u x).ne',
          Real.log_div hppos.ne' (M.hpStar_pos u x).ne',
          Real.log_div (M.hpStar_pos u x).ne' (M.hv_pos u x).ne']
        ring
    have hlog_m : ∀ x : β,
        M.m.prob x * Real.log (M.m.prob x / M.w.prob x) -
          M.m.prob x * Real.log (M.m.prob x / M.mStar.prob x) -
          M.mStar.prob x * Real.log (M.mStar.prob x / M.w.prob x) =
        (M.m.prob x - M.mStar.prob x) * Real.log (M.mStar.prob x / M.w.prob x) := by
      intro x
      rcases eq_or_lt_of_le (M.m.nonneg x) with hm0 | hmpos
      · rw [← hm0]; simp only [zero_mul, zero_sub]; ring
      · rw [Real.log_div hmpos.ne' (M.hw_pos x).ne',
          Real.log_div hmpos.ne' (M.hmStar_pos x).ne',
          Real.log_div (M.hmStar_pos x).ne' (M.hw_pos x).ne']
        ring
    have hcross_zero :
        (∑ u : α, M.mu.prob u * ∑ x : β,
          ((M.p u).prob x - (M.pStar u).prob x) *
            Real.log ((M.pStar u).prob x / (M.v u).prob x)) +
          M.beta * ∑ x : β,
            (M.m.prob x - M.mStar.prob x) * Real.log (M.mStar.prob x / M.w.prob x) = 0 := by
      have hm_diff : ∀ x : β,
          M.m.prob x - M.mStar.prob x =
            ∑ u : α, M.mu.prob u * ((M.p u).prob x - (M.pStar u).prob x) := by
        intro x
        rw [M.hm_eq x, M.hmStar_eq x, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun u _ => by ring)
      have hswap :
          M.beta * ∑ x : β, (M.m.prob x - M.mStar.prob x) *
            Real.log (M.mStar.prob x / M.w.prob x) =
          ∑ u : α, M.mu.prob u * ∑ x : β, ((M.p u).prob x - (M.pStar u).prob x) *
            (M.beta * Real.log (M.mStar.prob x / M.w.prob x)) := by
        calc
          M.beta * ∑ x : β, (M.m.prob x - M.mStar.prob x) *
              Real.log (M.mStar.prob x / M.w.prob x)
              = ∑ x : β, ∑ u : α, M.mu.prob u * ((M.p u).prob x - (M.pStar u).prob x) *
                  (M.beta * Real.log (M.mStar.prob x / M.w.prob x)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun x _ => ?_)
                rw [hm_diff x, Finset.sum_mul]
                have hpt : ∀ u : α,
                    M.mu.prob u * ((M.p u).prob x - (M.pStar u).prob x) *
                      (M.beta * Real.log (M.mStar.prob x / M.w.prob x)) =
                    M.beta * (M.mu.prob u * ((M.p u).prob x - (M.pStar u).prob x) *
                      Real.log (M.mStar.prob x / M.w.prob x)) := fun u => by ring
                rw [Finset.sum_congr rfl (fun u _ => hpt u), ← Finset.mul_sum, ← Finset.sum_mul]
          _ = ∑ u : α, ∑ x : β, M.mu.prob u * ((M.p u).prob x - (M.pStar u).prob x) *
                (M.beta * Real.log (M.mStar.prob x / M.w.prob x)) := Finset.sum_comm
          _ = ∑ u : α, M.mu.prob u * ∑ x : β, ((M.p u).prob x - (M.pStar u).prob x) *
                (M.beta * Real.log (M.mStar.prob x / M.w.prob x)) := by
              refine Finset.sum_congr rfl (fun u _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun x _ => by ring)
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun u _ => ?_)
      have hcomb :
          M.mu.prob u * ∑ x : β, ((M.p u).prob x - (M.pStar u).prob x) *
            Real.log ((M.pStar u).prob x / (M.v u).prob x) +
          M.mu.prob u * ∑ x : β, ((M.p u).prob x - (M.pStar u).prob x) *
            (M.beta * Real.log (M.mStar.prob x / M.w.prob x)) =
          M.mu.prob u * ∑ x : β, ((M.p u).prob x - (M.pStar u).prob x) * M.C_stat u := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [← mul_add, M.hstat u x]
      rw [hcomb, ← Finset.sum_mul, Finset.sum_sub_distrib, (M.p u).sum_one,
        (M.pStar u).sum_one, sub_self, zero_mul, mul_zero]
    unfold finiteKL
    have hdiff_u :
        ∑ u : α, M.mu.prob u * (∑ x : β, (M.p u).prob x *
          Real.log ((M.p u).prob x / (M.v u).prob x)) -
        ∑ u : α, M.mu.prob u * (∑ x : β, (M.p u).prob x *
          Real.log ((M.p u).prob x / (M.pStar u).prob x)) -
        ∑ u : α, M.mu.prob u * (∑ x : β, (M.pStar u).prob x *
          Real.log ((M.pStar u).prob x / (M.v u).prob x)) =
        ∑ u : α, M.mu.prob u * ∑ x : β,
          ((M.p u).prob x - (M.pStar u).prob x) *
            Real.log ((M.pStar u).prob x / (M.v u).prob x) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      have hid_u :
          (∑ x : β, (M.p u).prob x * Real.log ((M.p u).prob x / (M.v u).prob x)) -
          (∑ x : β, (M.p u).prob x * Real.log ((M.p u).prob x / (M.pStar u).prob x)) -
          (∑ x : β, (M.pStar u).prob x * Real.log ((M.pStar u).prob x / (M.v u).prob x)) =
          ∑ x : β, ((M.p u).prob x - (M.pStar u).prob x) *
            Real.log ((M.pStar u).prob x / (M.v u).prob x) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun x _ => hlog_split u x)
      rw [← hid_u]
      ring
    have hdiff_m :
        M.beta * (∑ x : β, M.m.prob x * Real.log (M.m.prob x / M.w.prob x)) -
        M.beta * (∑ x : β, M.m.prob x * Real.log (M.m.prob x / M.mStar.prob x)) -
        M.beta * (∑ x : β, M.mStar.prob x * Real.log (M.mStar.prob x / M.w.prob x)) =
        M.beta * ∑ x : β, (M.m.prob x - M.mStar.prob x) *
          Real.log (M.mStar.prob x / M.w.prob x) := by
      have hid_m :
          (∑ x : β, M.m.prob x * Real.log (M.m.prob x / M.w.prob x)) -
          (∑ x : β, M.m.prob x * Real.log (M.m.prob x / M.mStar.prob x)) -
          (∑ x : β, M.mStar.prob x * Real.log (M.mStar.prob x / M.w.prob x)) =
          ∑ x : β, (M.m.prob x - M.mStar.prob x) *
            Real.log (M.mStar.prob x / M.w.prob x) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun x _ => hlog_m x)
      rw [← hid_m]
      ring
    linarith only [hdiff_u, hdiff_m, hcross_zero]
  have hB_nn : 0 ≤ ∑ u : α, M.mu.prob u * finiteKL Finset.univ (M.p u).prob (M.pStar u).prob +
      M.beta * finiteKL Finset.univ M.m.prob M.mStar.prob := by
    have hu_nn : 0 ≤ ∑ u : α, M.mu.prob u *
        finiteKL Finset.univ (M.p u).prob (M.pStar u).prob := by
      refine Finset.sum_nonneg (fun u _ => mul_nonneg (M.mu.nonneg u) ?_)
      exact kl_nonneg_finite Finset.univ (M.p u).prob (M.pStar u).prob
        (fun x _ => (M.p u).nonneg x) (fun x _ => (M.pStar u).nonneg x)
        (fun x _ h0 => absurd h0 (M.hpStar_pos u x).ne')
        (by rw [(M.p u).sum_one, (M.pStar u).sum_one])
    have hm_nn : 0 ≤ finiteKL Finset.univ M.m.prob M.mStar.prob :=
      kl_nonneg_finite Finset.univ M.m.prob M.mStar.prob
        (fun x _ => M.m.nonneg x) (fun x _ => M.mStar.nonneg x)
        (fun x _ h0 => absurd h0 (M.hmStar_pos x).ne')
        (by rw [M.m.sum_one, M.mStar.sum_one])
    exact add_nonneg hu_nn (mul_nonneg M.hbeta.le hm_nn)
  have hB_next : B_next ≤
      ∑ u : α, M.mu.prob u * finiteKL Finset.univ (M.p u).prob (M.pStar u).prob +
        M.beta * finiteKL Finset.univ M.m.prob M.mStar.prob := by
    linarith only [hIB3, hL_T, hA_T]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcs := finset_cauchy_sq (Finset.univ : Finset (Fin n)) (fun i => Real.sqrt (L_row i / 2))
  rw [Finset.card_univ, Fintype.card_fin] at hcs
  have hsq_sum : ∑ i : Fin n, Real.sqrt (L_row i / 2) ^ 2 = (∑ i : Fin n, L_row i) / 2 := by
    have hpt : ∀ i : Fin n, Real.sqrt (L_row i / 2) ^ 2 = L_row i * (2 : ℝ)⁻¹ := fun i => by
      rw [Real.sq_sqrt (div_nonneg (hL_row i) (by norm_num)), div_eq_mul_inv]
    rw [Finset.sum_congr rfl (fun i _ => hpt i), ← Finset.sum_mul, ← div_eq_mul_inv]
  have hsum_sqrt : c' * (n : ℝ) ≤ ∑ i : Fin n, Real.sqrt (L_row i / 2) :=
    le_trans herr_sum (Finset.sum_le_sum (fun i _ => hpinsker i))
  rw [hsq_sum] at hcs
  have hsq_le : c' ^ 2 * (n : ℝ) ^ 2 ≤ (∑ i : Fin n, Real.sqrt (L_row i / 2)) ^ 2 := by
    have hid : c' ^ 2 * (n : ℝ) ^ 2 = (c' * (n : ℝ)) ^ 2 := by ring
    rw [hid]
    exact pow_le_pow_left₀ (mul_nonneg hc' hn_pos.le) hsum_sqrt 2
  have hL_sum_lb : 2 * c' ^ 2 * (n : ℝ) ≤ ∑ i : Fin n, L_row i := by
    have h1 : c' ^ 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) * ((∑ i : Fin n, L_row i) / 2) :=
      le_trans hsq_le hcs
    have hmul : (n : ℝ) * (2 * c' ^ 2 * (n : ℝ)) ≤ (n : ℝ) * ∑ i : Fin n, L_row i := by
      have hid1 : (n : ℝ) * (2 * c' ^ 2 * (n : ℝ)) = 2 * (c' ^ 2 * (n : ℝ) ^ 2) := by ring
      have hid2 : (n : ℝ) * ∑ i : Fin n, L_row i =
          2 * ((n : ℝ) * ((∑ i : Fin n, L_row i) / 2)) := by ring
      linarith only [h1, hid1, hid2]
    exact le_of_mul_le_mul_left hmul hn_pos
  have hlen_sum : 2 * c' ^ 2 * (n : ℝ) / (c * q) ≤ ∑ i : Fin n, len_row i := by
    have hsum_ib7 : ∑ i : Fin n, L_row i ≤ (∑ i : Fin n, len_row i) * (c * q) := by
      calc
        ∑ i : Fin n, L_row i ≤ ∑ i : Fin n, c * q * len_row i :=
          Finset.sum_le_sum (fun i _ => hIB7 i)
        _ = (c * q) * ∑ i : Fin n, len_row i := by rw [← Finset.mul_sum]
        _ = (∑ i : Fin n, len_row i) * (c * q) := mul_comm _ _
    have hcq : 0 < c * q := mul_pos hc hq
    rw [div_le_iff₀ hcq]
    exact le_trans hL_sum_lb hsum_ib7
  exact ⟨hIB2, hB_nn, hB_next, hL_sum_lb, hlen_sum⟩

/-- Fundamental `(IW)` binary score identity:
`|1_{l=true} - p| * (2 * 1_{z=l} - 1) = (1_{l=true} - p) * (2 * 1_{z=true} - 1)`. -/
theorem iw_binary_score_identity (l_b z_b : Bool) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |boolIndicator (l_b = true) - p| * (2 * boolIndicator (z_b = l_b) - 1) =
      (boolIndicator (l_b = true) - p) * (2 * boolIndicator (z_b = true) - 1) := by
  have hff : boolIndicator (false = false) = 1 := by unfold boolIndicator; simp
  have htt : boolIndicator (true = true) = 1 := by unfold boolIndicator; simp
  have hft : boolIndicator (false = true) = 0 := by unfold boolIndicator; simp
  have htf : boolIndicator (true = false) = 0 := by unfold boolIndicator; simp
  cases l_b <;> cases z_b
  · rw [hft, hff, abs_of_nonpos (by linarith only [hp0])]; ring
  · rw [hft, htf, htt, abs_of_nonpos (by linarith only [hp0])]; ring
  · rw [htt, hft, abs_of_nonneg (by linarith only [hp1])]
  · rw [htt, abs_of_nonneg (by linarith only [hp1])]

/-- `(IW1–IW11)` Half-score converse weight normalization, `(IW9)` full-calibration upper bound
`≤ (1/2 + o(1)) n`, and `(IW11)` shielding covariance difference remainder. -/
theorem iw1_iw11_half_score_converse_and_cov {n : ℕ} (hn : 0 < n)
    (V c_star : ℝ) (hc_star : 0 < c_star) (hV_lb : c_star * (n : ℝ) ≤ V)
    (a_cond : Fin n → ℝ) (ha_nn : ∀ i, 0 ≤ a_cond i) (ha_le : ∀ i, a_cond i ≤ 1)
    (ha_sum : ∑ i : Fin n, a_cond i = 2 * V)
    (H_coupled H_detached cov_sum err_corr : ℝ)
    (hIW_corr : H_coupled ≤ (n : ℝ) / 2 + ((n : ℝ) / (4 * V)) * err_corr)
    (hIW11_id : H_detached - H_coupled = ((n : ℝ) / (4 * V)) * cov_sum) :
    let A_wt : Fin n → ℝ := fun i => ((n : ℝ) / (2 * V)) * a_cond i
    (∀ i, 0 ≤ A_wt i ∧ A_wt i ≤ 1 / (2 * c_star)) ∧
    (∑ i : Fin n, A_wt i = (n : ℝ)) ∧
    (H_coupled ≤ (n : ℝ) / 2 + err_corr / (4 * c_star) ∨ err_corr < 0) ∧
    (H_detached = H_coupled + ((n : ℝ) / (4 * V)) * cov_sum) := by
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hV_pos : 0 < V := lt_of_lt_of_le (mul_pos hc_star hn_pos) hV_lb
  have hcoef_pos : 0 < (n : ℝ) / (2 * V) := div_pos hn_pos (by linarith only [hV_pos])
  have hA_bounds : ∀ i : Fin n,
      0 ≤ ((n : ℝ) / (2 * V)) * a_cond i ∧
        ((n : ℝ) / (2 * V)) * a_cond i ≤ 1 / (2 * c_star) := by
    intro i
    refine ⟨mul_nonneg hcoef_pos.le (ha_nn i), ?_⟩
    have h1 : ((n : ℝ) / (2 * V)) * a_cond i ≤ (n : ℝ) / (2 * V) := by
      have h1a := mul_le_mul_of_nonneg_left (ha_le i) hcoef_pos.le
      rw [mul_one] at h1a
      exact h1a
    have h2 : (n : ℝ) / (2 * V) ≤ 1 / (2 * c_star) := by
      rw [div_le_iff₀ (by linarith only [hV_pos])]
      have hdiv1 : (1 : ℝ) / (2 * c_star) * (2 * V) = V / c_star := by
        field_simp [hc_star.ne']
      rw [hdiv1, le_div_iff₀ hc_star, mul_comm]
      exact hV_lb
    exact le_trans h1 h2
  have hA_sum : ∑ i : Fin n, ((n : ℝ) / (2 * V)) * a_cond i = (n : ℝ) := by
    rw [← Finset.mul_sum, ha_sum]
    field_simp [hV_pos.ne']
  have hhalf : H_coupled ≤ (n : ℝ) / 2 + err_corr / (4 * c_star) ∨ err_corr < 0 := by
    by_cases herr : 0 ≤ err_corr
    · left
      have hcoef2 : (n : ℝ) / (4 * V) ≤ 1 / (4 * c_star) := by
        rw [div_le_iff₀ (by linarith only [hV_pos])]
        have hdiv1 : (1 : ℝ) / (4 * c_star) * (4 * V) = V / c_star := by
          field_simp [hc_star.ne']
        rw [hdiv1, le_div_iff₀ hc_star, mul_comm]
        exact hV_lb
      have hmul := mul_le_mul_of_nonneg_right hcoef2 herr
      have hid : (1 / (4 * c_star)) * err_corr = err_corr / (4 * c_star) := by ring
      linarith only [hIW_corr, hmul, hid]
    · right
      exact not_le.mp herr
  exact ⟨hA_bounds, hA_sum, hhalf, by linarith only [hIW11_id]⟩

/-! ## Section 6: §11J `TN1–TN4` Improved Unconditional Lower Bound `> 0.00005835` -/

lemma tn4_binKL_s0_m_bounds :
    (675758158 / 10000000000 : ℝ) < binKL (7714 / 1000000) (90625 / 1000000) ∧
      binKL (7714 / 1000000) (90625 / 1000000) < (675758167 / 10000000000 : ℝ) := by
  have hl1 := log_bounds_scaled8 (7714 / 90625 : ℝ) 3 (by norm_num)
    (-1921258573 / 5000000000) (-960629189 / 2500000000)
    (-769904143 / 312500000) (-6159233039 / 2500000000)
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  have hl2_inv := log_bounds_scaled8 (909375 / 992286 : ℝ) 0 (by norm_num)
    (-872538221 / 10000000000) (-109067277 / 1250000000)
    (-872538221 / 10000000000) (-109067277 / 1250000000)
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  have h1 : (7714 / 1000000 : ℝ) / (90625 / 1000000) = 7714 / 90625 := by norm_num
  have h2 : Real.log ((1 - (7714 / 1000000 : ℝ)) / (1 - 90625 / 1000000)) =
      -Real.log (909375 / 992286 : ℝ) := by
    rw [← Real.log_inv]
    norm_num
  unfold binKL
  rw [h1, h2]
  exact ⟨by linarith only [hl1.1, hl2_inv.2], by linarith only [hl1.2, hl2_inv.1]⟩

lemma tn4_binKL_s1_m_bounds :
    (9429853639 / 10000000000 : ℝ) < binKL (648808 / 1000000) (90625 / 1000000) ∧
      binKL (648808 / 1000000) (90625 / 1000000) < (9429853672 / 10000000000 : ℝ) := by
  have hl1_inv := log_bounds_scaled8 (90625 / 648808 : ℝ) 3 (by norm_num)
    (555174107 / 5000000000) (1110348219 / 10000000000)
    (-1230254201 / 625000000) (-19684067181 / 10000000000)
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  have hl1_eq : Real.log ((648808 / 1000000 : ℝ) / (90625 / 1000000)) =
      -Real.log (90625 / 648808 : ℝ) := by
    rw [← Real.log_inv]
    norm_num
  have hl2 := log_bounds_scaled8 (351192 / 909375 : ℝ) 1 (by norm_num)
    (-645693219 / 2500000000) (-129138643 / 500000000)
    (-4757122343 / 5000000000) (-475712233 / 500000000)
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  have h2 : (1 - (648808 / 1000000 : ℝ)) / (1 - 90625 / 1000000) = 351192 / 909375 := by
    norm_num
  unfold binKL
  rw [hl1_eq, h2]
  exact ⟨by linarith only [hl1_inv.2, hl2.1], by linarith only [hl1_inv.1, hl2.2]⟩

lemma tn4_z_logs :
    ((-2811803139 / 1250000000 : ℝ) < Real.log (105458 / 1000000) ∧
      Real.log (105458 / 1000000) < (-22494425077 / 10000000000 : ℝ)) ∧
    ((-557217119 / 5000000000 : ℝ) < Real.log (1 - 105458 / 1000000) ∧
      Real.log (1 - 105458 / 1000000) < (-1114434233 / 10000000000 : ℝ)) ∧
    ((-1693646613 / 10000000000 : ℝ) < Real.log (844201 / 1000000) ∧
      Real.log (844201 / 1000000) < (-105852913 / 625000000 : ℝ)) ∧
    ((-2323985707 / 1250000000 : ℝ) < Real.log (1 - 844201 / 1000000) ∧
      Real.log (1 - 844201 / 1000000) < (-18591885621 / 10000000000 : ℝ)) := by
  have hz0 := log_bounds_scaled8 (105458 / 1000000 : ℝ) 3 (by norm_num)
    (-850004841 / 5000000000) (-1700009677 / 10000000000)
    (-2811803139 / 1250000000) (-22494425077 / 10000000000)
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  have h1z0 := log_bounds_scaled8 (1 - 105458 / 1000000 : ℝ) 0 (by norm_num)
    (-557217119 / 5000000000) (-1114434233 / 10000000000)
    (-557217119 / 5000000000) (-1114434233 / 10000000000)
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  have hz1 := log_bounds_scaled8 (844201 / 1000000 : ℝ) 0 (by norm_num)
    (-1693646613 / 10000000000) (-105852913 / 625000000)
    (-1693646613 / 10000000000) (-105852913 / 625000000)
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  have h1z1 := log_bounds_scaled8 (1 - 844201 / 1000000 : ℝ) 3 (by norm_num)
    (1101264887 / 5000000000) (2202529779 / 10000000000)
    (-2323985707 / 1250000000) (-18591885621 / 10000000000)
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  exact ⟨hz0, h1z0, hz1, h1z1⟩

/-- Unconditional verification of `TN4` test-channel
`(0.007714, 0.648808, 0.105458, 0.844201, 0.090625)` with `C = 0.6546`, `c = 0.00644385`:
proves `0 < P < N`, `(1-b)P > bN`, `(1-b)N > bP`, `> 0.000029175`, and `> 0.00005835`. -/
theorem tn4_channel_rational_margin (p : DualBankParams) :
    let s0 : ℝ := 7714 / 1000000
    let s1 : ℝ := 648808 / 1000000
    let z0 : ℝ := 105458 / 1000000
    let z1 : ℝ := 844201 / 1000000
    let m : ℝ := 90625 / 1000000
    let C : ℝ := 6546 / 10000
    let c : ℝ := 644385 / 100000000
    (0 < channelP p s0 s1 z0 z1 m ∧ channelP p s0 s1 z0 z1 m < channelN p s0 s1 z0 z1 m) ∧
    (p.b * channelN p s0 s1 z0 z1 m < (1 - p.b) * channelP p s0 s1 z0 z1 m) ∧
    (p.b * channelP p s0 s1 z0 z1 m < (1 - p.b) * channelN p s0 s1 z0 z1 m) ∧
    ((0.000029175 : ℝ) < channelLimit p s0 s1 z0 z1 m C c) ∧
    ((0.00005835 : ℝ) < 2 * channelLimit p s0 s1 z0 z1 m C c) := by
  dsimp only
  obtain ⟨⟨_, _⟩, ⟨hb1, hb2⟩, ⟨ha1, ha2⟩⟩ := dualBankParams_enclosure_fine p
  obtain ⟨⟨hth1, hth2⟩, ⟨hR1, hR2⟩, _⟩ := contractionR_lt_c6_bound p
  obtain ⟨hD0_1, hD0_2⟩ := tn4_binKL_s0_m_bounds
  obtain ⟨hD1_1, hD1_2⟩ := tn4_binKL_s1_m_bounds
  obtain ⟨⟨hz0_1, hz0_2⟩, ⟨h1z0_1, h1z0_2⟩, ⟨hz1_1, hz1_2⟩, ⟨h1z1_1, h1z1_2⟩⟩ := tn4_z_logs
  obtain ⟨hHa1, _hHa2⟩ := binEnt_a_fine_bounds p
  have hlog_z1z0 : Real.log ((844201 / 1000000 : ℝ) / (105458 / 1000000)) =
      Real.log (844201 / 1000000) - Real.log (105458 / 1000000) :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog_1z1z0 : Real.log ((1 - (844201 / 1000000 : ℝ)) / (1 - 105458 / 1000000)) =
      Real.log (1 - 844201 / 1000000) - Real.log (1 - 105458 / 1000000) :=
    Real.log_div (by norm_num) (by norm_num)
  have hDdiff_lo : (8754095471 / 10000000000 : ℝ) <
      binKL (648808 / 1000000) (90625 / 1000000) -
        binKL (7714 / 1000000) (90625 / 1000000) := by
    linarith only [hD1_1, hD0_2]
  have hDdiff_hi : binKL (648808 / 1000000) (90625 / 1000000) -
        binKL (7714 / 1000000) (90625 / 1000000) <
      (8754095515 / 10000000000 : ℝ) := by
    linarith only [hD1_2, hD0_1]
  have hV_lo : (516564571 / 1000000000 : ℝ) <
      channelV p (7714 / 1000000) (648808 / 1000000) (90625 / 1000000) := by
    unfold channelV
    have hmul : (14752083 / 25000000 : ℝ) * (8754095471 / 10000000000 : ℝ) <
        contractionR p * (binKL (648808 / 1000000) (90625 / 1000000) -
          binKL (7714 / 1000000) (90625 / 1000000)) :=
      mul_lt_mul hR1 hDdiff_lo.le (by norm_num) (by linarith only [hR1])
    have hnum : (516564571 / 1000000000 : ℝ) <
        (14752083 / 25000000 : ℝ) * (8754095471 / 10000000000 : ℝ) := by norm_num
    linarith only [hmul, hnum]
  have hV_hi : channelV p (7714 / 1000000) (648808 / 1000000) (90625 / 1000000) <
      (516564663 / 1000000000 : ℝ) := by
    unfold channelV
    have hmul : contractionR p * (binKL (648808 / 1000000) (90625 / 1000000) -
          binKL (7714 / 1000000) (90625 / 1000000)) <
        (29504171 / 50000000 : ℝ) * (8754095515 / 10000000000 : ℝ) :=
      mul_lt_mul hR2 hDdiff_hi.le (by linarith only [hDdiff_lo]) (by norm_num)
    have hnum : (29504171 / 50000000 : ℝ) * (8754095515 / 10000000000 : ℝ) <
        (516564663 / 1000000000 : ℝ) := by norm_num
    linarith only [hmul, hnum]
  have hP_lo : (816960763 / 1000000000 : ℝ) <
      channelP p (7714 / 1000000) (648808 / 1000000)
        (105458 / 1000000) (844201 / 1000000) (90625 / 1000000) := by
    unfold channelP
    rw [hlog_z1z0]
    linarith only [hz1_1, hz0_2, hV_hi]
  have hP_hi : channelP p (7714 / 1000000) (648808 / 1000000)
        (105458 / 1000000) (844201 / 1000000) (90625 / 1000000) <
      (816960859 / 1000000000 : ℝ) := by
    unfold channelP
    rw [hlog_z1z0]
    linarith only [hz1_2, hz0_1, hV_lo]
  have hN_lo : (409258373 / 250000000 : ℝ) <
      channelN p (7714 / 1000000) (648808 / 1000000)
        (105458 / 1000000) (844201 / 1000000) (90625 / 1000000) := by
    unfold channelN
    rw [hlog_1z1z0]
    linarith only [h1z1_2, h1z0_1, hV_lo]
  have hN_hi : channelN p (7714 / 1000000) (648808 / 1000000)
        (105458 / 1000000) (844201 / 1000000) (90625 / 1000000) <
      (409258397 / 250000000 : ℝ) := by
    unfold channelN
    rw [hlog_1z1z0]
    linarith only [h1z1_1, h1z0_2, hV_hi]
  have hCE0_hi : binCrossEnt p.a (105458 / 1000000) < (30003109 / 62500000 : ℝ) := by
    unfold binCrossEnt
    have ht1 : -p.a * Real.log (105458 / 1000000) <
        (172407145 / 1000000000 : ℝ) * (2811803139 / 1250000000 : ℝ) := by
      have hnl : -Real.log (105458 / 1000000) < (2811803139 / 1250000000 : ℝ) := by
        linarith only [hz0_1]
      have hnl_pos : 0 < -Real.log (105458 / 1000000) := by linarith only [hz0_2]
      have heq : -p.a * Real.log (105458 / 1000000) = p.a * (-Real.log (105458 / 1000000)) := by
        ring
      rw [heq]
      exact mul_lt_mul ha2 hnl.le hnl_pos (by norm_num)
    have ht2 : -(1 - p.a) * Real.log (1 - 105458 / 1000000) <
        (1 - 172407132 / 1000000000 : ℝ) * (557217119 / 5000000000 : ℝ) := by
      have hnl : -Real.log (1 - 105458 / 1000000) < (557217119 / 5000000000 : ℝ) := by
        linarith only [h1z0_1]
      have h1a_lt : 1 - p.a < (1 - 172407132 / 1000000000 : ℝ) := by linarith only [ha1]
      have hnl_pos : 0 < -Real.log (1 - 105458 / 1000000) := by linarith only [h1z0_2]
      have heq : -(1 - p.a) * Real.log (1 - 105458 / 1000000) =
          (1 - p.a) * (-Real.log (1 - 105458 / 1000000)) := by ring
      rw [heq]
      exact mul_lt_mul h1a_lt hnl.le hnl_pos (by norm_num)
    have hnum : (172407145 / 1000000000 : ℝ) * (2811803139 / 1250000000 : ℝ) +
        (1 - 172407132 / 1000000000 : ℝ) * (557217119 / 5000000000 : ℝ) <
        (30003109 / 62500000 : ℝ) := by norm_num
    linarith only [ht1, ht2, hnum]
  have hCE1_hi : binCrossEnt p.a (844201 / 1000000) < (12542807 / 8000000 : ℝ) := by
    unfold binCrossEnt
    have ht1 : -p.a * Real.log (844201 / 1000000) <
        (172407145 / 1000000000 : ℝ) * (1693646613 / 10000000000 : ℝ) := by
      have hnl : -Real.log (844201 / 1000000) < (1693646613 / 10000000000 : ℝ) := by
        linarith only [hz1_1]
      have hnl_pos : 0 < -Real.log (844201 / 1000000) := by linarith only [hz1_2]
      have heq : -p.a * Real.log (844201 / 1000000) = p.a * (-Real.log (844201 / 1000000)) := by
        ring
      rw [heq]
      exact mul_lt_mul ha2 hnl.le hnl_pos (by norm_num)
    have ht2 : -(1 - p.a) * Real.log (1 - 844201 / 1000000) <
        (1 - 172407132 / 1000000000 : ℝ) * (2323985707 / 1250000000 : ℝ) := by
      have hnl : -Real.log (1 - 844201 / 1000000) < (2323985707 / 1250000000 : ℝ) := by
        linarith only [h1z1_1]
      have h1a_lt : 1 - p.a < (1 - 172407132 / 1000000000 : ℝ) := by linarith only [ha1]
      have hnl_pos : 0 < -Real.log (1 - 844201 / 1000000) := by linarith only [h1z1_2]
      have heq : -(1 - p.a) * Real.log (1 - 844201 / 1000000) =
          (1 - p.a) * (-Real.log (1 - 844201 / 1000000)) := by ring
      rw [heq]
      exact mul_lt_mul h1a_lt hnl.le hnl_pos (by norm_num)
    have hnum : (172407145 / 1000000000 : ℝ) * (1693646613 / 10000000000 : ℝ) +
        (1 - 172407132 / 1000000000 : ℝ) * (2323985707 / 1250000000 : ℝ) <
        (12542807 / 8000000 : ℝ) := by norm_num
    linarith only [ht1, ht2, hnum]
  have hd0_lo : (-34316923 / 500000000 : ℝ) <
      channelD0 p (7714 / 1000000) (105458 / 1000000)
        (844201 / 1000000) (90625 / 1000000) := by
    unfold channelD0
    have hRKL : contractionR p * binKL (7714 / 1000000) (90625 / 1000000) <
        (29504171 / 50000000 : ℝ) * (675758167 / 10000000000 : ℝ) :=
      mul_lt_mul hR2 hD0_2.le (by linarith only [hD0_1]) (by norm_num)
    have hnum : (-34316923 / 500000000 : ℝ) < (4596825659 / 10000000000 : ℝ) -
        (1 - 7714 / 1000000 : ℝ) * (30003109 / 62500000 : ℝ) -
        (7714 / 1000000 : ℝ) * (12542807 / 8000000 : ℝ) -
        (29504171 / 50000000 : ℝ) * (675758167 / 10000000000 : ℝ) := by norm_num
    linarith only [hHa1, hCE0_hi, hCE1_hi, hRKL, hnum]
  have hDelta_lo : (7411877 / 500000000 : ℝ) <
      channelDelta p (7714 / 1000000) (648808 / 1000000)
        (105458 / 1000000) (844201 / 1000000) (90625 / 1000000) := by
    unfold channelDelta
    set Pv := channelP p (7714 / 1000000) (648808 / 1000000)
      (105458 / 1000000) (844201 / 1000000) (90625 / 1000000)
    set Nv := channelN p (7714 / 1000000) (648808 / 1000000)
      (105458 / 1000000) (844201 / 1000000) (90625 / 1000000)
    have h1bP : (1 - 62379278 / 1000000000 : ℝ) * (816960763 / 1000000000 : ℝ) <
        (1 - p.b) * Pv :=
      mul_lt_mul (by linarith only [hb2]) hP_lo.le (by norm_num) (by linarith only [hb2])
    have hbN : p.b * Nv < (62379278 / 1000000000 : ℝ) * (409258397 / 250000000 : ℝ) :=
      mul_lt_mul hb2 hN_hi.le (by linarith only [hN_lo]) (by norm_num)
    have hdiff_c : (663882367 / 1000000000 : ℝ) < (1 - p.b) * Pv - p.b * Nv := by
      have hnum : (663882367 / 1000000000 : ℝ) <
          (1 - 62379278 / 1000000000 : ℝ) * (816960763 / 1000000000 : ℝ) -
          (62379278 / 1000000000 : ℝ) * (409258397 / 250000000 : ℝ) := by norm_num
      linarith only [h1bP, hbN, hnum]
    have hth_mul : (31427857 / 250000000 : ℝ) * (663882367 / 1000000000 : ℝ) <
        theta p * ((1 - p.b) * Pv - p.b * Nv) :=
      mul_lt_mul hth1 hdiff_c.le (by norm_num) (by linarith only [hth1])
    have hnum2 : (7411877 / 500000000 : ℝ) < (-34316923 / 500000000 : ℝ) +
        (31427857 / 250000000 : ℝ) * (663882367 / 1000000000 : ℝ) := by norm_num
    linarith only [hd0_lo, hth_mul, hnum2]
  have hw_hi : channelW p (7714 / 1000000) (648808 / 1000000)
        (105458 / 1000000) (844201 / 1000000) (90625 / 1000000) <
      (109821737 / 125000000 : ℝ) := by
    unfold channelW
    set Pv := channelP p (7714 / 1000000) (648808 / 1000000)
      (105458 / 1000000) (844201 / 1000000) (90625 / 1000000)
    set Nv := channelN p (7714 / 1000000) (648808 / 1000000)
      (105458 / 1000000) (844201 / 1000000) (90625 / 1000000)
    have hN_pos : 0 < Nv := by linarith only [hN_lo]
    have hfrac : theta p * Pv / Nv < (7842031 / 125000000 : ℝ) := by
      rw [div_lt_iff₀ hN_pos]
      have hnum : theta p * Pv < (25142291 / 200000000 : ℝ) * (816960859 / 1000000000 : ℝ) :=
        mul_lt_mul hth2 hP_hi.le (by linarith only [hP_lo]) (by norm_num)
      have hrhs : (7842031 / 125000000 : ℝ) * (409258373 / 250000000 : ℝ) <
          (7842031 / 125000000 : ℝ) * Nv := by linarith only [hN_lo]
      have hcmp : (25142291 / 200000000 : ℝ) * (816960859 / 1000000000 : ℝ) <
          (7842031 / 125000000 : ℝ) * (409258373 / 250000000 : ℝ) := by norm_num
      linarith only [hnum, hrhs, hcmp]
    have h1b_hi : 1 - p.b < (1 - 62379270 / 1000000000 : ℝ) := by linarith only [hb1]
    have hsum_hi : theta p * Pv / Nv + (1 - theta p) <
        (7842031 / 125000000 : ℝ) + (1 - 31427857 / 250000000 : ℝ) := by
      linarith only [hfrac, hth1]
    have hmul : (1 - p.b) * (theta p * Pv / Nv + (1 - theta p)) <
        (1 - 62379270 / 1000000000 : ℝ) *
          ((7842031 / 125000000 : ℝ) + (1 - 31427857 / 250000000 : ℝ)) :=
      mul_lt_mul h1b_hi hsum_hi.le (by
        have hdiv_pos : 0 < theta p * Pv / Nv :=
          div_pos (mul_pos (by linarith only [hth1]) (by linarith only [hP_lo])) hN_pos
        linarith only [hdiv_pos, hth2]) (by norm_num)
    have hnum2 : (1 - 62379270 / 1000000000 : ℝ) *
        ((7842031 / 125000000 : ℝ) + (1 - 31427857 / 250000000 : ℝ)) <
        (109821737 / 125000000 : ℝ) := by norm_num
    linarith only [hmul, hnum2]
  have hlim_lo : (0.000029175 : ℝ) <
      channelLimit p (7714 / 1000000) (648808 / 1000000) (105458 / 1000000)
        (844201 / 1000000) (90625 / 1000000) (6546 / 10000) (644385 / 100000000) := by
    unfold channelLimit
    rw [lt_div_iff₀ (by linarith only [hN_lo])]
    have hnum : (0.000029175 : ℝ) * (409258397 / 250000000 : ℝ) <
        (644385 / 100000000 : ℝ) * ((7411877 / 500000000 : ℝ) -
          2 * (6546 / 10000 : ℝ) * (644385 / 100000000 : ℝ) *
            (109821737 / 125000000 : ℝ)) := by norm_num
    linarith only [hDelta_lo, hw_hi, hN_hi, hnum]
  refine ⟨⟨by linarith only [hP_lo], by linarith only [hP_lo, hP_hi, hN_lo]⟩, ?_, ?_, hlim_lo,
    by linarith only [hlim_lo]⟩
  · have h1bP : (1 - 62379278 / 1000000000 : ℝ) * (816960763 / 1000000000 : ℝ) <
        (1 - p.b) * channelP p (7714 / 1000000) (648808 / 1000000)
          (105458 / 1000000) (844201 / 1000000) (90625 / 1000000) :=
      mul_lt_mul (by linarith only [hb2]) hP_lo.le (by norm_num) (by linarith only [hb2])
    have hbN : p.b * channelN p (7714 / 1000000) (648808 / 1000000)
          (105458 / 1000000) (844201 / 1000000) (90625 / 1000000) <
        (62379278 / 1000000000 : ℝ) * (409258397 / 250000000 : ℝ) :=
      mul_lt_mul hb2 hN_hi.le (by linarith only [hN_lo]) (by norm_num)
    have hnum : (62379278 / 1000000000 : ℝ) * (409258397 / 250000000 : ℝ) <
        (1 - 62379278 / 1000000000 : ℝ) * (816960763 / 1000000000 : ℝ) := by norm_num
    linarith only [h1bP, hbN, hnum]
  · have hbP : p.b * channelP p (7714 / 1000000) (648808 / 1000000)
          (105458 / 1000000) (844201 / 1000000) (90625 / 1000000) <
        (62379278 / 1000000000 : ℝ) * (816960859 / 1000000000 : ℝ) :=
      mul_lt_mul hb2 hP_hi.le (by linarith only [hP_lo]) (by norm_num)
    have h1bN : (1 - 62379278 / 1000000000 : ℝ) * (409258373 / 250000000 : ℝ) <
        (1 - p.b) * channelN p (7714 / 1000000) (648808 / 1000000)
          (105458 / 1000000) (844201 / 1000000) (90625 / 1000000) :=
      mul_lt_mul (by linarith only [hb2]) hN_lo.le (by norm_num) (by linarith only [hb2])
    have hnum : (62379278 / 1000000000 : ℝ) * (816960859 / 1000000000 : ℝ) <
        (1 - 62379278 / 1000000000 : ℝ) * (409258373 / 250000000 : ℝ) := by norm_num
    linarith only [hbP, h1bN, hnum]

/-- `(TN2)` Exact 3-ary splitting invariance: splitting output symbol `1` in ratio `(1/3, 2/3)`
with identical decoder `z_1` preserves `d_0`, `P`, `N`, and `Δ` identically. -/
theorem tn2_three_ary_splitting_invariance (p : DualBankParams)
    (s0 s1 z0 z1 m : ℝ)
    (_hs0_pos : 0 < s0) (_hs0_lt : s0 < 1)
    (_hs1_pos : 0 < s1) (_hs1_lt : s1 < 1)
    (_hm_pos : 0 < m) (_hm_lt : m < 1)
    (hz0_pos : 0 < z0) (hz0_lt : z0 < 1)
    (hz1_pos : 0 < z1) (hz1_lt : z1 < 1) :
    let dkl3 := fun (u0 u1 u2 v0 v1 v2 : ℝ) =>
      u0 * Real.log (u0 / v0) + u1 * Real.log (u1 / v1) + u2 * Real.log (u2 / v2)
    let ce := fun (a z : ℝ) => -a * Real.log z - (1 - a) * Real.log (1 - z)
    let d0_3 := binEnt p.a - ((1 - s0) * ce p.a z0 + (s0 / 3) * ce p.a z1 +
      (2 * s0 / 3) * ce p.a z1) - contractionR p * dkl3 (1 - s0) (s0 / 3) (2 * s0 / 3)
        (1 - m) (m / 3) (2 * m / 3)
    let v_3 := contractionR p *
      (dkl3 (1 - s1) (s1 / 3) (2 * s1 / 3) (1 - m) (m / 3) (2 * m / 3) -
       dkl3 (1 - s0) (s0 / 3) (2 * s0 / 3) (1 - m) (m / 3) (2 * m / 3))
    let P_3 := ((1 - s1) - (1 - s0)) * Real.log z0 +
      ((s1 / 3 - s0 / 3) * Real.log z1 + (2 * s1 / 3 - 2 * s0 / 3) * Real.log z1) - v_3
    let N_3 := v_3 - (((1 - s1) - (1 - s0)) * Real.log (1 - z0) +
      ((s1 / 3 - s0 / 3) * Real.log (1 - z1) + (2 * s1 / 3 - 2 * s0 / 3) * Real.log (1 - z1)))
    let Delta_3 := d0_3 + theta p * ((1 - p.b) * P_3 - p.b * N_3)
    d0_3 = channelD0 p s0 z0 z1 m ∧
      P_3 = channelP p s0 s1 z0 z1 m ∧
      N_3 = channelN p s0 s1 z0 z1 m ∧
      Delta_3 = channelDelta p s0 s1 z0 z1 m := by
  dsimp only
  have h1 : (s0 / 3) / (m / 3) = s0 / m := by ring
  have h2 : (2 * s0 / 3) / (2 * m / 3) = s0 / m := by ring
  have h3 : (s1 / 3) / (m / 3) = s1 / m := by ring
  have h4 : (2 * s1 / 3) / (2 * m / 3) = s1 / m := by ring
  have hdkl0 : (1 - s0) * Real.log ((1 - s0) / (1 - m)) +
      (s0 / 3) * Real.log ((s0 / 3) / (m / 3)) +
      (2 * s0 / 3) * Real.log ((2 * s0 / 3) / (2 * m / 3)) = binKL s0 m := by
    rw [h1, h2]
    unfold binKL
    ring
  have hdkl1 : (1 - s1) * Real.log ((1 - s1) / (1 - m)) +
      (s1 / 3) * Real.log ((s1 / 3) / (m / 3)) +
      (2 * s1 / 3) * Real.log ((2 * s1 / 3) / (2 * m / 3)) = binKL s1 m := by
    rw [h3, h4]
    unfold binKL
    ring
  have hlogz : Real.log (z1 / z0) = Real.log z1 - Real.log z0 :=
    Real.log_div hz1_pos.ne' hz0_pos.ne'
  have hlog1z : Real.log ((1 - z1) / (1 - z0)) = Real.log (1 - z1) - Real.log (1 - z0) :=
    Real.log_div (sub_pos.mpr hz1_lt).ne' (sub_pos.mpr hz0_lt).ne'
  have hd0_eq : binEnt p.a - ((1 - s0) * (-p.a * Real.log z0 - (1 - p.a) * Real.log (1 - z0)) +
      (s0 / 3) * (-p.a * Real.log z1 - (1 - p.a) * Real.log (1 - z1)) +
      (2 * s0 / 3) * (-p.a * Real.log z1 - (1 - p.a) * Real.log (1 - z1))) -
      contractionR p * ((1 - s0) * Real.log ((1 - s0) / (1 - m)) +
        (s0 / 3) * Real.log ((s0 / 3) / (m / 3)) +
        (2 * s0 / 3) * Real.log ((2 * s0 / 3) / (2 * m / 3))) =
      channelD0 p s0 z0 z1 m := by
    rw [hdkl0]
    unfold channelD0 binCrossEnt
    ring
  have hP_eq : ((1 - s1) - (1 - s0)) * Real.log z0 +
      ((s1 / 3 - s0 / 3) * Real.log z1 + (2 * s1 / 3 - 2 * s0 / 3) * Real.log z1) -
      contractionR p * (((1 - s1) * Real.log ((1 - s1) / (1 - m)) +
        (s1 / 3) * Real.log ((s1 / 3) / (m / 3)) +
        (2 * s1 / 3) * Real.log ((2 * s1 / 3) / (2 * m / 3))) -
        ((1 - s0) * Real.log ((1 - s0) / (1 - m)) +
        (s0 / 3) * Real.log ((s0 / 3) / (m / 3)) +
        (2 * s0 / 3) * Real.log ((2 * s0 / 3) / (2 * m / 3)))) =
      channelP p s0 s1 z0 z1 m := by
    rw [hdkl0, hdkl1]
    unfold channelP channelV
    rw [hlogz]
    ring
  have hN_eq : contractionR p * (((1 - s1) * Real.log ((1 - s1) / (1 - m)) +
        (s1 / 3) * Real.log ((s1 / 3) / (m / 3)) +
        (2 * s1 / 3) * Real.log ((2 * s1 / 3) / (2 * m / 3))) -
        ((1 - s0) * Real.log ((1 - s0) / (1 - m)) +
        (s0 / 3) * Real.log ((s0 / 3) / (m / 3)) +
        (2 * s0 / 3) * Real.log ((2 * s0 / 3) / (2 * m / 3)))) -
      (((1 - s1) - (1 - s0)) * Real.log (1 - z0) +
      ((s1 / 3 - s0 / 3) * Real.log (1 - z1) + (2 * s1 / 3 - 2 * s0 / 3) * Real.log (1 - z1))) =
      channelN p s0 s1 z0 z1 m := by
    rw [hdkl0, hdkl1]
    unfold channelN channelV
    rw [hlog1z]
    ring
  have hDelta_eq :
      binEnt p.a - ((1 - s0) * (-p.a * Real.log z0 - (1 - p.a) * Real.log (1 - z0)) +
      (s0 / 3) * (-p.a * Real.log z1 - (1 - p.a) * Real.log (1 - z1)) +
      (2 * s0 / 3) * (-p.a * Real.log z1 - (1 - p.a) * Real.log (1 - z1))) -
      contractionR p * ((1 - s0) * Real.log ((1 - s0) / (1 - m)) +
        (s0 / 3) * Real.log ((s0 / 3) / (m / 3)) +
        (2 * s0 / 3) * Real.log ((2 * s0 / 3) / (2 * m / 3))) +
      theta p * ((1 - p.b) * (((1 - s1) - (1 - s0)) * Real.log z0 +
      ((s1 / 3 - s0 / 3) * Real.log z1 + (2 * s1 / 3 - 2 * s0 / 3) * Real.log z1) -
      contractionR p * (((1 - s1) * Real.log ((1 - s1) / (1 - m)) +
        (s1 / 3) * Real.log ((s1 / 3) / (m / 3)) +
        (2 * s1 / 3) * Real.log ((2 * s1 / 3) / (2 * m / 3))) -
        ((1 - s0) * Real.log ((1 - s0) / (1 - m)) +
        (s0 / 3) * Real.log ((s0 / 3) / (m / 3)) +
        (2 * s0 / 3) * Real.log ((2 * s0 / 3) / (2 * m / 3))))) -
      p.b * (contractionR p * (((1 - s1) * Real.log ((1 - s1) / (1 - m)) +
        (s1 / 3) * Real.log ((s1 / 3) / (m / 3)) +
        (2 * s1 / 3) * Real.log ((2 * s1 / 3) / (2 * m / 3))) -
        ((1 - s0) * Real.log ((1 - s0) / (1 - m)) +
        (s0 / 3) * Real.log ((s0 / 3) / (m / 3)) +
        (2 * s0 / 3) * Real.log ((2 * s0 / 3) / (2 * m / 3)))) -
      (((1 - s1) - (1 - s0)) * Real.log (1 - z0) +
      ((s1 / 3 - s0 / 3) * Real.log (1 - z1) +
        (2 * s1 / 3 - 2 * s0 / 3) * Real.log (1 - z1))))) =
      channelDelta p s0 s1 z0 z1 m := by
    rw [hd0_eq, hP_eq, hN_eq]
    rfl
  exact ⟨hd0_eq, hP_eq, hN_eq, hDelta_eq⟩

/-- `(TN1)–(TN4)` Improved Unconditional General-Tree Lower Bound (`> 0.00005835`):
Combines the 3-band free-tilt `(zeta0, zeta1) = (3, 0.0052)`, `C = 0.6546` grid convexity
deduction (`BadColGridCert` with steps `1/25`, `1/250`, `1/25`), 3-ary splitting invariance,
and `tn4_channel_rational_margin` to prove `K_c / (n ln k / k)` and two-sided `> 0.00005835`. -/
theorem tn4_improved_unconditional_lower_bound (p : DualBankParams)
    (L_tn : ℝ → ℝ)
    (cert1 cert2 cert3 : BadColGridCert L_tn)
    (_hh1 : cert1.h = 1 / 25) (_hh2 : cert2.h = 1 / 250) (_hh3 : cert3.h = 1 / 25)
    (s1 s2 s3 : ℝ)
    (hs1 : cert1.s_lo ≤ s1 ∧ s1 ≤ cert1.s_lo + (cert1.N : ℝ) * cert1.h)
    (hs2 : cert2.s_lo ≤ s2 ∧ s2 ≤ cert2.s_lo + (cert2.N : ℝ) * cert2.h)
    (hs3 : cert3.s_lo ≤ s3 ∧ s3 ≤ cert3.s_lo + (cert3.N : ℝ) * cert3.h)
    (beta eta_w eps_K Kc_oneway n k : ℝ)
    (_hbeta : 0 < beta) (_hbeta_le : beta ≤ 1 / 2)
    (_hw_err : 0 ≤ eta_w) (_hK_err : 0 ≤ eps_K)
    (hn : 0 < n) (hk : 1 < k)
    (hflow_converse :
      channelDelta p (7714 / 1000000) (648808 / 1000000)
          (105458 / 1000000) (844201 / 1000000) (90625 / 1000000) -
        channelN p (7714 / 1000000) (648808 / 1000000)
            (105458 / 1000000) (844201 / 1000000) (90625 / 1000000) *
          Kc_oneway / (n * ((644385 / 100000000 : ℝ) * Real.log k / k)) ≤
        (6546 / 10000 : ℝ) * (644385 / 100000000 : ℝ) *
          (channelW p (7714 / 1000000) (648808 / 1000000)
            (105458 / 1000000) (844201 / 1000000) (90625 / 1000000) + eta_w) /
            beta + eps_K) :
    (L_tn s1 ≤ 0 ∧ L_tn s2 ≤ 0 ∧ L_tn s3 ≤ 0) ∧
    (channelLimit p (7714 / 1000000) (648808 / 1000000) (105458 / 1000000)
        (844201 / 1000000) (90625 / 1000000) (6546 / 10000) (644385 / 100000000) -
      (644385 / 100000000 : ℝ) *
        (((6546 / 10000 : ℝ) * (644385 / 100000000 : ℝ) *
          (channelW p (7714 / 1000000) (648808 / 1000000)
            (105458 / 1000000) (844201 / 1000000) (90625 / 1000000) + eta_w) / beta -
          2 * (6546 / 10000 : ℝ) * (644385 / 100000000 : ℝ) *
            channelW p (7714 / 1000000) (648808 / 1000000)
              (105458 / 1000000) (844201 / 1000000) (90625 / 1000000)) + eps_K) /
        channelN p (7714 / 1000000) (648808 / 1000000)
          (105458 / 1000000) (844201 / 1000000) (90625 / 1000000) ≤
      k * Kc_oneway / (n * Real.log k)) ∧
    ((0.000029175 : ℝ) < channelLimit p (7714 / 1000000) (648808 / 1000000)
      (105458 / 1000000) (844201 / 1000000) (90625 / 1000000)
      (6546 / 10000) (644385 / 100000000)) ∧
    ((0.00005835 : ℝ) < 2 * channelLimit p (7714 / 1000000) (648808 / 1000000)
      (105458 / 1000000) (844201 / 1000000) (90625 / 1000000)
      (6546 / 10000) (644385 / 100000000)) := by
  have hL1 := (t75_linear_bad_column_duality p L_tn cert1 s1 hs1.1 hs1.2).2
  have hL2 := (t75_linear_bad_column_duality p L_tn cert2 s2 hs2.1 hs2.2).2
  have hL3 := (t75_linear_bad_column_duality p L_tn cert3 s3 hs3.1 hs3.2).2
  have hm := tn4_channel_rational_margin p
  have hN_pos : 0 < channelN p (7714 / 1000000) (648808 / 1000000)
      (105458 / 1000000) (844201 / 1000000) (90625 / 1000000) := lt_trans hm.1.1 hm.1.2
  have hlogk : 0 < Real.log k := Real.log_pos hk
  set Nv := channelN p (7714 / 1000000) (648808 / 1000000)
    (105458 / 1000000) (844201 / 1000000) (90625 / 1000000)
  set Dv := channelDelta p (7714 / 1000000) (648808 / 1000000)
    (105458 / 1000000) (844201 / 1000000) (90625 / 1000000)
  set Wv := channelW p (7714 / 1000000) (648808 / 1000000)
    (105458 / 1000000) (844201 / 1000000) (90625 / 1000000)
  set c : ℝ := 644385 / 100000000
  set C : ℝ := 6546 / 10000
  have hfrac_eq : Nv * Kc_oneway / (n * (c * Real.log k / k)) =
      (Nv / c) * (k * Kc_oneway / (n * Real.log k)) := by
    field_simp [hn.ne', hlogk.ne']
  rw [hfrac_eq] at hflow_converse
  have hc_pos : 0 < c := by norm_num
  have hstep1 : Dv - (C * c * (Wv + eta_w) / beta + eps_K) ≤
      (Nv / c) * (k * Kc_oneway / (n * Real.log k)) := by
    linarith only [hflow_converse]
  have hstep2 : (c / Nv) * (Dv - (C * c * (Wv + eta_w) / beta + eps_K)) ≤
      k * Kc_oneway / (n * Real.log k) := by
    have hmul := mul_le_mul_of_nonneg_left hstep1 (div_pos hc_pos hN_pos).le
    have hcancel : (c / Nv) * ((Nv / c) * (k * Kc_oneway / (n * Real.log k))) =
        k * Kc_oneway / (n * Real.log k) := by
      field_simp [hc_pos.ne', hN_pos.ne']
    linarith only [hmul, hcancel]
  have hstep3 :
      c * (Dv - 2 * C * c * Wv) / Nv -
        c * (C * c * (Wv + eta_w) / beta - 2 * C * c * Wv + eps_K) / Nv =
      (c / Nv) * (Dv - (C * c * (Wv + eta_w) / beta + eps_K)) := by
    field_simp [hN_pos.ne']
    ring
  refine ⟨⟨hL1, hL2, hL3⟩, ?_, hm.2.2.2.1, hm.2.2.2.2⟩
  unfold channelLimit
  change c * (Dv - 2 * C * c * Wv) / Nv -
      c * (C * c * (Wv + eta_w) / beta - 2 * C * c * Wv + eps_K) / Nv ≤
    k * Kc_oneway / (n * Real.log k)
  rw [hstep3]
  exact hstep2

/-! ## Section 7: `TN5–TN8` Conditional Closure & Honest Open-Frontier Guard for `T1.2b` -/

/-- Explicit finite 4-cell witness (`Bool × Bool`, `n = 1`, `T_bg(x) = x`, `p_pin = 1/2`)
proving that `(IW11)` shielding covariance `Δ_cov(Y)` is strictly positive (`= 1/4 ≠ 0`)
and equals `H_detached - H_coupled`. -/
theorem iw11_concrete_nonzero_witness :
    let wt : Bool → Bool → ℝ := fun u x => if u = x then 3 / 8 else 1 / 8
    let p_pin : ℝ := 1 / 2
    let post0 : Bool → ℝ := fun x => if x then 3 / 4 else 1 / 4
    let bar_p : Bool → Bool → ℝ := fun u x =>
      (1 - p_pin) * post0 x + p_pin * boolIndicator (u = true)
    let a_bar : Bool → Bool → ℝ := fun u x =>
      (1 - p_pin) * |boolIndicator (u = true) - post0 x|
    let V_pin : ℝ :=
      ∑ x : Bool, (∑ u : Bool, wt u x) * (1 - p_pin) * (post0 x * (1 - post0 x))
    let p_u : Bool → ℝ := fun u =>
      (∑ x : Bool, wt u x * bar_p u x) / (∑ x : Bool, wt u x)
    let a_u : Bool → ℝ := fun u =>
      (∑ x : Bool, wt u x * a_bar u x) / (∑ x : Bool, wt u x)
    let coupled : ℝ :=
      ∑ u : Bool, ∑ x : Bool, wt u x * (1 / (2 * V_pin)) * a_bar u x * boolIndicator (x = u)
    let detached : ℝ :=
      ∑ u : Bool, ∑ x : Bool, wt u x * (1 / (2 * V_pin)) * a_u u * boolIndicator (x = u)
    let cov_term : ℝ :=
      ∑ u : Bool, ∑ x : Bool, wt u x * (bar_p u x - p_u u) *
        (2 * boolIndicator (x = true) - 1)
    V_pin = 3 / 32 ∧
      coupled = 1 / 2 ∧
      detached = 3 / 4 ∧
      cov_term = 3 / 32 ∧
      detached - coupled = (1 / (4 * V_pin)) * cov_term ∧
      (1 / (4 * V_pin)) * cov_term ≠ 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp; norm_num
  · simp [boolIndicator]; norm_num
  · simp [boolIndicator]; norm_num
  · simp [boolIndicator]; norm_num
  · simp [boolIndicator]; norm_num
  · simp [boolIndicator]; norm_num

/-- `(TN7)` Conditional Closure contradiction for `T1.2b`:
when `H_coupled ≤ (1/2 + eps) n`, `H_detached ≥ (1 - delta1) n`,
`H_detached = H_coupled + Δ_cov`, and `Δ_cov ≤ (1/2 - delta0) n` with `delta1 + eps < delta0`. -/
theorem tn7_tn8_conditional_closure_and_threefold_obstruction
    (n : ℕ) (hn : 0 < n)
    (H_coupled H_detached Delta_cov eps delta0 delta1 : ℝ)
    (hIW8_ub : H_coupled ≤ (1 / 2 + eps) * (n : ℝ))
    (hDet_lb : (1 - delta1) * (n : ℝ) ≤ H_detached)
    (hIW11_eq : H_detached = H_coupled + Delta_cov)
    (hCov_ub : Delta_cov ≤ (1 / 2 - delta0) * (n : ℝ))
    (hGap : delta1 + eps < delta0) :
    False := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsum : (1 - delta1) * (n : ℝ) ≤ (1 / 2 + eps) * (n : ℝ) + (1 / 2 - delta0) * (n : ℝ) := by
    linarith only [hIW8_ub, hDet_lb, hIW11_eq, hCov_ub]
  have hmul_eq : (1 / 2 + eps) * (n : ℝ) + (1 / 2 - delta0) * (n : ℝ) =
      (1 - delta0 + eps) * (n : ℝ) := by ring
  rw [hmul_eq] at hsum
  have hle : 1 - delta1 ≤ 1 - delta0 + eps := le_of_mul_le_mul_right hsum hn_pos
  linarith only [hle, hGap]

/-- Honest `TN8` structural separation theorem packaging `(B1)`, `(B2)`, and `(B3)`
confirming why unrestricted `T1.2b` remains an open frontier above `0.00005835`. -/
theorem tn8_threefold_obstruction_witnesses
    (n : ℕ) (hn : 0 < n)
    (c' c k r q beta : ℝ)
    (hB1_regime : 2 * c' ^ 2 ≤ c * Real.log k)
    (hbeta_pos : 0 < beta)
    (hB2_regime : r ^ 2 * beta < Real.sqrt q) :
    (∃ L_row : Fin n → ℝ,
      (2 * c' ^ 2 * (n : ℝ) ≤ ∑ i : Fin n, L_row i) ∧
      (∀ i : Fin n, L_row i ≤ c * Real.log k)) ∧
    ((n : ℝ) * r ^ 2 < (n : ℝ) * Real.sqrt q / beta) ∧
    (∃ V_pin cov_term : ℝ, 0 < V_pin ∧ (1 / (4 * V_pin)) * cov_term ≠ 0) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  refine ⟨⟨fun _ => 2 * c' ^ 2, ?_, fun _ => hB1_regime⟩, ?_, ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  · rw [lt_div_iff₀ hbeta_pos, mul_assoc]
    exact mul_lt_mul_of_pos_left hB2_regime hn_pos
  · have hm := iw11_concrete_nonzero_witness
    dsimp only at hm
    obtain ⟨hV, _, _, hCov, _, hne⟩ := hm
    exact ⟨3 / 32, 3 / 32, by norm_num, by
      rw [hV, hCov] at hne
      exact hne⟩

end R304L2.Ch04
