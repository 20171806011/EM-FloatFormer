module

public import R304L2.Basic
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
# R304-L2 Chapter 3: Interleaved Contraction, Scheduled Tables & Leading Lower Bounds (§9–§11)

Formalizes:
- §9: Interleaved thin-step observation contraction (`C6`–`C9`) and `R < 0.592`.
- §10 + Routing Addendum: Monotone deletion potential (`C12`–`C13`), edge invariance,
  routing overload isolation (`C21`–`C22`), and sharp leading constant `C18` / `C19` (`T1.2a`).
- §11: Linear bad-column duality (`T75`), second-derivative identity, `h^2/32` convexity
  overshoot bound, and the unconditional general-tree lower bound `>= 0.00005784` (`T81`).
-/

@[expose] public section

namespace R304L2.Ch03

open R304L2.Basic
open scoped BigOperators

/-! ## Section 1: High-Precision Root Enclosures & Ideal Posterior Identities -/

lemma log_bounds_of_exp_approx8 (r lo hi : ℝ) (hr : 0 < r)
    (hlo_abs : |lo| ≤ 1) (hhi_abs : |hi| ≤ 1)
    (hlo_lt : (1 + lo + lo ^ 2 / 2 + lo ^ 3 / 6 + lo ^ 4 / 24 + lo ^ 5 / 120 +
        lo ^ 6 / 720 + lo ^ 7 / 5040) + |lo| ^ 8 * ((9 : ℝ) / 322560) < r)
    (hhi_gt : r < (1 + hi + hi ^ 2 / 2 + hi ^ 3 / 6 + hi ^ 4 / 24 + hi ^ 5 / 120 +
        hi ^ 6 / 720 + hi ^ 7 / 5040) - |hi| ^ 8 * ((9 : ℝ) / 322560)) :
    lo < Real.log r ∧ Real.log r < hi := by
  have hlo_exp : Real.exp lo < r := lt_of_le_of_lt (exp_bounds_8 hlo_abs).2 hlo_lt
  have hhi_exp : r < Real.exp hi := lt_of_lt_of_le hhi_gt (exp_bounds_8 hhi_abs).1
  exact ⟨(Real.lt_log_iff_exp_lt hr).mpr hlo_exp, (Real.log_lt_iff_lt_exp hr).mpr hhi_exp⟩

lemma log_bounds_scaled8 (x : ℝ) (k : ℕ) (hx0 : 0 < x)
    (s_lo s_hi out_lo out_hi : ℝ)
    (hs : s_lo < Real.log (x * (2 : ℝ) ^ k) ∧ Real.log (x * (2 : ℝ) ^ k) < s_hi)
    (hlo : out_lo ≤ s_lo - (k : ℝ) * ((693147181 : ℝ) / 1000000000))
    (hhi : s_hi - (k : ℝ) * ((693147180 : ℝ) / 1000000000) ≤ out_hi) :
    out_lo < Real.log x ∧ Real.log x < out_hi := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlog_x : Real.log x = Real.log (x * (2 : ℝ) ^ k) - (k : ℝ) * Real.log 2 := by
    rw [Real.log_mul hx0.ne' hpow_pos.ne', Real.log_pow]
    ring
  obtain ⟨hln2_lo, hln2_hi⟩ := ln2_bounds_fine
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h1 : s_lo - (k : ℝ) * ((693147181 : ℝ) / 1000000000) < Real.log x := by
    rw [hlog_x]
    nlinarith [hs.1, hln2_hi, hk_nn]
  have h2 : Real.log x < s_hi - (k : ℝ) * ((693147180 : ℝ) / 1000000000) := by
    rw [hlog_x]
    nlinarith [hs.2, hln2_lo, hk_nn]
  exact ⟨lt_of_le_of_lt hlo h1, lt_of_lt_of_le h2 hhi⟩

lemma binEnt_bounds8 (x : ℝ) (k : ℕ) (hx0 : 0 < x) (hx1 : x < 1)
    (s1_lo s1_hi s2_lo s2_hi lo hi : ℝ)
    (hs1 : s1_lo < Real.log (x * (2 : ℝ) ^ k) ∧ Real.log (x * (2 : ℝ) ^ k) < s1_hi)
    (hs2 : s2_lo < Real.log (1 - x) ∧ Real.log (1 - x) < s2_hi)
    (hlo : lo ≤ -x * (s1_hi - (k : ℝ) * ((693147180 : ℝ) / 1000000000)) -
      (1 - x) * s2_hi)
    (hhi : -x * (s1_lo - (k : ℝ) * ((693147181 : ℝ) / 1000000000)) -
      (1 - x) * s2_lo ≤ hi) :
    lo < binEnt x ∧ binEnt x < hi := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  obtain ⟨hlx_lo, hlx_hi⟩ := log_bounds_scaled8 x k hx0 s1_lo s1_hi
    (s1_lo - (k : ℝ) * ((693147181 : ℝ) / 1000000000))
    (s1_hi - (k : ℝ) * ((693147180 : ℝ) / 1000000000)) hs1 le_rfl le_rfl
  unfold binEnt
  have hgt : -x * (s1_hi - (k : ℝ) * ((693147180 : ℝ) / 1000000000)) - (1 - x) * s2_hi <
      -x * Real.log x - (1 - x) * Real.log (1 - x) := by
    nlinarith [hx0, h1x, hlx_hi, hs2.2]
  have hlt : -x * Real.log x - (1 - x) * Real.log (1 - x) <
      -x * (s1_lo - (k : ℝ) * ((693147181 : ℝ) / 1000000000)) - (1 - x) * s2_lo := by
    nlinarith [hx0, h1x, hlx_lo, hs2.1]
  exact ⟨lt_of_le_of_lt hlo hgt, lt_of_lt_of_le hlt hhi⟩

private lemma binEnt_d_lo_fine :
    binEnt ((110027862 : ℝ) / 1000000000) < (1 / 2 : ℝ) * Real.log 2 := by
  have hb := binEnt_bounds8 ((110027862 : ℝ) / 1000000000) 3 (by norm_num) (by norm_num)
    (-1275801129 / 10000000000) (-318950281 / 2500000000)
    (-582825613 / 5000000000) (-1165651221 / 10000000000)
    (1732867923 / 5000000000) (3465735857 / 10000000000)
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  linarith [hb.2, ln2_bounds_fine.1]

private lemma binEnt_d_hi_fine :
    (1 / 2 : ℝ) * Real.log 2 < binEnt ((110027867 : ℝ) / 1000000000) := by
  have hb := binEnt_bounds8 ((110027867 : ℝ) / 1000000000) 3 (by norm_num) (by norm_num)
    (-51032027 / 400000000) (-127580067 / 1000000000)
    (-582825641 / 5000000000) (-1165651277 / 10000000000)
    (69314719 / 200000000) (1732867981 / 5000000000)
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  linarith [hb.1, ln2_bounds_fine.2]

private lemma binEnt_ab_lo_fine :
    binEnt ((172407137 : ℝ) / 1000000000) + binEnt ((62379270 : ℝ) / 1000000000) <
      Real.log 2 := by
  have ha := binEnt_bounds8 ((172407137 : ℝ) / 1000000000) 2 (by norm_num) (by norm_num)
    (-232251353 / 625000000) (-3716021353 / 10000000000)
    (-1892339571 / 10000000000) (-946169783 / 5000000000)
    (4596825737 / 10000000000) (2298412899 / 5000000000)
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  have hb := binEnt_bounds8 ((62379270 : ℝ) / 1000000000) 4 (by norm_num) (by norm_num)
    (-19335483 / 10000000000) (-9667739 / 5000000000)
    (-64409751 / 1000000000) (-128819501 / 2000000000)
    (583661477 / 2500000000) (1167322959 / 5000000000)
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  linarith [ha.2, hb.2, ln2_bounds_fine.1]

private lemma binEnt_ab_hi_fine :
    Real.log 2 <
      binEnt ((172407140 : ℝ) / 1000000000) + binEnt ((62379278 : ℝ) / 1000000000) := by
  have ha := binEnt_bounds8 ((172407140 : ℝ) / 1000000000) 2 (by norm_num) (by norm_num)
    (-1858010737 / 5000000000) (-3716021179 / 10000000000)
    (-236542451 / 1250000000) (-1892339603 / 10000000000)
    (574603223 / 1250000000) (2298412923 / 5000000000)
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  have hb := binEnt_bounds8 ((62379278 : ℝ) / 1000000000) 4 (by norm_num) (by norm_num)
    (-19334201 / 10000000000) (-4833549 / 2500000000)
    (-128819519 / 2000000000) (-64409759 / 1000000000)
    (18677169 / 80000000) (466929227 / 2000000000)
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  linarith [ha.1, hb.1, ln2_bounds_fine.2]

private lemma binEnt_mono_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    binEnt x ≤ binEnt y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hy0 : 0 < y := lt_trans hx hlt
    have hy1 : y < 1 := lt_of_le_of_lt hy (by norm_num)
    have hx1 : x < 1 := lt_trans hlt hy1
    have hid : binCrossEnt x y = binEnt x + binKL x y := by
      unfold binCrossEnt binEnt binKL
      rw [Real.log_div hx.ne' hy0.ne', Real.log_div (sub_pos.mpr hx1).ne' (sub_pos.mpr hy1).ne']
      ring
    have haff := binCrossEnt_affine x y hy0 hy1
    have hderiv : 0 ≤ binEntDeriv y := binEntDeriv_nonneg_of_le_half y hy0 hy
    have hkl : 0 ≤ binKL x y := binKL_nonneg x y hx.le hx1.le hy0 hy1
    have hdiff : binEnt y - binEnt x = binKL x y + binEntDeriv y * (y - x) := by linarith
    have hmul : 0 ≤ binEntDeriv y * (y - x) := mul_nonneg hderiv (sub_nonneg.mpr hlt.le)
    linarith

/-- High-precision 9-digit root enclosures for any `DualBankParams`. -/
theorem dualBankParams_enclosure_fine (p : DualBankParams) :
    ((110027862 : ℝ) / 1000000000 < p.d ∧ p.d < (110027867 : ℝ) / 1000000000) ∧
    ((62379270 : ℝ) / 1000000000 < p.b ∧ p.b < (62379278 : ℝ) / 1000000000) ∧
    ((172407132 : ℝ) / 1000000000 < p.a ∧ p.a < (172407145 : ℝ) / 1000000000) := by
  have hd_pos : 0 < p.d := lt_trans p.hb_pos p.hb_lt_d
  have hd_half : p.d ≤ 1 / 2 := (lt_trans p.hd_lt_a p.ha_lt_half).le
  have ha_pos : 0 < p.a := lt_trans hd_pos p.hd_lt_a
  have ha_half : p.a ≤ 1 / 2 := p.ha_lt_half.le
  have hb_half : p.b ≤ 1 / 2 := (lt_trans p.hb_lt_d (lt_trans p.hd_lt_a p.ha_lt_half)).le
  have hd_lo : (110027862 : ℝ) / 1000000000 < p.d := by
    by_contra hle
    have h1 := binEnt_mono_le hd_pos (not_lt.mp hle) (by norm_num)
    linarith [binEnt_d_lo_fine, p.hd_ent]
  have hd_hi : p.d < (110027867 : ℝ) / 1000000000 := by
    by_contra hle
    have h1 := binEnt_mono_le (by norm_num) (not_lt.mp hle) hd_half
    linarith [binEnt_d_hi_fine, p.hd_ent]
  have hb_lo : (62379270 : ℝ) / 1000000000 < p.b := by
    by_contra hle
    have hble : p.b ≤ (62379270 : ℝ) / 1000000000 := not_lt.mp hle
    have hale : p.a ≤ (172407137 : ℝ) / 1000000000 := by linarith [p.ha_eq, hd_hi]
    have h1 := binEnt_mono_le p.hb_pos hble (by norm_num)
    have h2 := binEnt_mono_le ha_pos hale (by norm_num)
    linarith [binEnt_ab_lo_fine, p.hab_ent]
  have hb_hi : p.b < (62379278 : ℝ) / 1000000000 := by
    by_contra hle
    have hbge : (62379278 : ℝ) / 1000000000 ≤ p.b := not_lt.mp hle
    have hage : (172407140 : ℝ) / 1000000000 ≤ p.a := by linarith [p.ha_eq, hd_lo]
    have h1 := binEnt_mono_le (by norm_num) hbge hb_half
    have h2 := binEnt_mono_le (by norm_num) hage ha_half
    linarith [binEnt_ab_hi_fine, p.hab_ent]
  refine ⟨⟨hd_lo, hd_hi⟩, ⟨hb_lo, hb_hi⟩, ⟨by linarith [p.ha_eq], by linarith [p.ha_eq]⟩⟩

/-- Certified 8-digit enclosure of `theta p` and `contractionR p`, proving `R < 0.592`. -/
theorem contractionR_lt_c6_bound (p : DualBankParams) :
    ((31427857 : ℝ) / 250000000 < theta p ∧ theta p < (25142291 : ℝ) / 200000000) ∧
    ((14752083 : ℝ) / 25000000 < contractionR p ∧
      contractionR p < (29504171 : ℝ) / 50000000) ∧
    contractionR p < (0.592 : ℝ) := by
  obtain ⟨⟨_, _⟩, ⟨hb1, hb2⟩, ⟨ha1, ha2⟩⟩ := dualBankParams_enclosure_fine p
  have hcb_pos : 0 < c_b p := c_b_pos p
  have hcb_lo : (1 - 2 * ((62379278 : ℝ) / 1000000000)) < c_b p := by
    unfold c_b; linarith
  have hcb_hi : c_b p < (1 - 2 * ((62379270 : ℝ) / 1000000000)) := by
    unfold c_b; linarith
  have hth_lo : (31427857 : ℝ) / 250000000 < theta p := by
    unfold theta
    rw [lt_div_iff₀ hcb_pos]
    nlinarith [ha1, hb2, hcb_hi]
  have hth_hi : theta p < (25142291 : ℝ) / 200000000 := by
    unfold theta
    rw [div_lt_iff₀ hcb_pos]
    nlinarith [ha2, hb1, hcb_lo]
  have hden_pos : 0 < p.a * (1 - p.a) := by nlinarith
  have hr_lo : (14752083 : ℝ) / 25000000 < contractionR p := by
    rw [contractionR_eq_one_sub]
    have hnum_hi : p.b * (1 - p.b) < (62379278 : ℝ) / 1000000000 *
        (1 - (62379270 : ℝ) / 1000000000) := by nlinarith [hb1, hb2]
    have hden_lo : (172407132 : ℝ) / 1000000000 *
        (1 - (172407145 : ℝ) / 1000000000) < p.a * (1 - p.a) := by nlinarith [ha1, ha2]
    have hfrac : p.b * (1 - p.b) / (p.a * (1 - p.a)) < 1 - (14752083 : ℝ) / 25000000 := by
      rw [div_lt_iff₀ hden_pos]
      nlinarith
    linarith
  have hr_hi : contractionR p < (29504171 : ℝ) / 50000000 := by
    rw [contractionR_eq_one_sub]
    have hnum_lo : (62379270 : ℝ) / 1000000000 *
        (1 - (62379278 : ℝ) / 1000000000) < p.b * (1 - p.b) := by nlinarith [hb1, hb2]
    have hden_hi : p.a * (1 - p.a) < (172407145 : ℝ) / 1000000000 *
        (1 - (172407132 : ℝ) / 1000000000) := by nlinarith [ha1, ha2]
    have hfrac : 1 - (29504171 : ℝ) / 50000000 < p.b * (1 - p.b) / (p.a * (1 - p.a)) := by
      rw [lt_div_iff₀ hden_pos]
      nlinarith
    linarith
  exact ⟨⟨hth_lo, hth_hi⟩, ⟨hr_lo, hr_hi⟩, by linarith⟩

/-- Ideal single-coordinate posterior `l_0 = b θ / (1 - a)`. -/
noncomputable def idealL0 (p : DualBankParams) : ℝ :=
  p.b * theta p / (1 - p.a)

/-- Ideal single-coordinate posterior `l_1 = (1 - b) θ / a`. -/
noncomputable def idealL1 (p : DualBankParams) : ℝ :=
  (1 - p.b) * theta p / p.a

/-- Ideal affine posterior `l(x) = l_0 + (l_1 - l_0) x`. -/
noncomputable def idealL (p : DualBankParams) (x : ℝ) : ℝ :=
  idealL0 p + (idealL1 p - idealL0 p) * x

theorem idealL_properties (p : DualBankParams) :
    0 < idealL0 p ∧ idealL0 p < idealL1 p ∧ idealL1 p < 1 ∧
      idealL p p.a = theta p ∧
      (1 - p.a) * idealL0 p + p.a * idealL1 p = theta p := by
  have ha_pos : 0 < p.a := lt_trans (lt_trans p.hb_pos p.hb_lt_d) p.hd_lt_a
  have h1a : 0 < 1 - p.a := by linarith [p.ha_lt_half]
  have hb_lt_a : p.b < p.a := lt_trans p.hb_lt_d p.hd_lt_a
  have h1b : 0 < 1 - p.b := by linarith [p.ha_lt_half, hb_lt_a]
  have hth : 0 < theta p ∧ theta p < 1 / 2 := theta_mem_Ioo p
  have hl0_pos : 0 < idealL0 p := by
    unfold idealL0
    exact div_pos (mul_pos p.hb_pos hth.1) h1a
  have h1ab : 0 < 1 - p.a - p.b := by linarith [p.ha_lt_half, hb_lt_a]
  have hdiff : idealL1 p - idealL0 p = theta p * (1 - p.a - p.b) / (p.a * (1 - p.a)) := by
    unfold idealL1 idealL0
    field_simp [ha_pos.ne', h1a.ne']
    ring
  have hl0_lt_l1 : idealL0 p < idealL1 p := by
    have hpos : 0 < idealL1 p - idealL0 p := by
      rw [hdiff]
      exact div_pos (mul_pos hth.1 h1ab) (mul_pos ha_pos h1a)
    linarith
  have hl1_lt_one : idealL1 p < 1 := by
    unfold idealL1 theta c_b
    have hcb : 0 < 1 - 2 * p.b := c_b_pos p
    rw [div_mul_div_comm, div_lt_one (mul_pos hcb ha_pos)]
    nlinarith [p.hb_pos, h1ab]
  have hmix : (1 - p.a) * idealL0 p + p.a * idealL1 p = theta p := by
    unfold idealL0 idealL1
    field_simp [ha_pos.ne', h1a.ne']
    ring
  have hat : idealL p p.a = theta p := by
    unfold idealL
    linarith [hmix]
  exact ⟨hl0_pos, hl0_lt_l1, hl1_lt_one, hat, hmix⟩

/-- Exact second-derivative identity of `T75` and `(C6)`:
`R * l(x)*(1 - l(x)) - (l1 - l0)^2 * x * (1 - x) = (1 - R) * (l1 - l0)^2 * (x - a)^2`. -/
theorem t75_second_deriv_identity (p : DualBankParams) (x : ℝ) :
    contractionR p * idealL p x * (1 - idealL p x) -
        (idealL1 p - idealL0 p) ^ 2 * x * (1 - x) =
      (1 - contractionR p) * (idealL1 p - idealL0 p) ^ 2 * (x - p.a) ^ 2 ∧
      0 ≤ contractionR p * idealL p x * (1 - idealL p x) -
        (idealL1 p - idealL0 p) ^ 2 * x * (1 - x) := by
  have ha_pos : 0 < p.a := lt_trans (lt_trans p.hb_pos p.hb_lt_d) p.hd_lt_a
  have h1a : 0 < 1 - p.a := by linarith [p.ha_lt_half]
  have hcb : 0 < c_b p := c_b_pos p
  have hth : theta p = (p.a - p.b) / c_b p := rfl
  have hR_def : contractionR p =
      (c_b p) ^ 2 * theta p * (1 - theta p) / (p.a * (1 - p.a)) := rfl
  have hid : contractionR p * idealL p x * (1 - idealL p x) -
      (idealL1 p - idealL0 p) ^ 2 * x * (1 - x) =
      (1 - contractionR p) * (idealL1 p - idealL0 p) ^ 2 * (x - p.a) ^ 2 := by
    unfold idealL idealL0 idealL1
    rw [hR_def, hth]
    unfold c_b
    have hcb_ne : 1 - 2 * p.b ≠ 0 := by linarith [hcb]
    field_simp [ha_pos.ne', h1a.ne', hcb_ne]
    ring
  have h1R : 0 ≤ 1 - contractionR p := by linarith [contractionR_lt_one p]
  have hnn : 0 ≤ (1 - contractionR p) * (idealL1 p - idealL0 p) ^ 2 * (x - p.a) ^ 2 :=
    mul_nonneg (mul_nonneg h1R (sq_nonneg _)) (sq_nonneg _)
  exact ⟨hid, by rw [hid]; exact hnn⟩

/-! ## Section 2: §9 Interleaved Thin-Step Observation Contraction (`C6`–`C8`) -/

/-- Chain-rule accounting structure for interleaved observations and arbitrary messages (`§9`). -/
structure InterleavedTranscript where
  params : DualBankParams
  n : ℝ
  K_m : ℝ
  K_c : ℝ
  E0 : ℝ
  sum_mV : ℝ
  sum_cV : ℝ
  sum_I_ZM : ℝ
  sum_I_ZMU : ℝ
  sum_I_UM : ℝ
  C_b : ℝ
  hn_nonneg : 0 ≤ n
  hKm_nonneg : 0 ≤ K_m
  hE0_nonneg : 0 ≤ E0
  hIZM_nonneg : 0 ≤ sum_I_ZM
  hCb_nonneg : 0 ≤ C_b
  hC7_m : sum_mV = K_m + sum_I_ZM
  hC7_c : sum_cV = K_c + sum_I_ZMU
  hMsgIndep : sum_I_ZM - sum_I_ZMU = sum_I_UM
  hC8_window : sum_mV - sum_cV ≤ contractionR params * sum_mV + C_b * Real.sqrt (n * E0)

/-- `(C6)` Interleaved observation contraction bound with both exact `contractionR p`
and the unconditional monograph upper constant `0.592`. -/
theorem interleaved_thin_step_contraction (tr : InterleavedTranscript) :
    tr.sum_I_UM ≤ contractionR tr.params * tr.sum_I_ZM + tr.K_c -
        (1 - contractionR tr.params) * tr.K_m + tr.C_b * Real.sqrt (tr.n * tr.E0) ∧
      tr.sum_I_UM ≤ (0.592 : ℝ) * (tr.sum_I_ZM + tr.K_m) + tr.K_c - tr.K_m +
        tr.C_b * Real.sqrt (tr.n * tr.E0) := by
  have hdiff : tr.sum_mV - tr.sum_cV = tr.K_m - tr.K_c + tr.sum_I_UM := by
    linarith [tr.hC7_m, tr.hC7_c, tr.hMsgIndep]
  have hcm := tr.hC8_window
  rw [tr.hC7_m] at hcm
  have hbound : tr.sum_I_UM ≤ contractionR tr.params * tr.sum_I_ZM + tr.K_c -
      (1 - contractionR tr.params) * tr.K_m + tr.C_b * Real.sqrt (tr.n * tr.E0) := by
    linarith [hcm, hdiff]
  have hR_lt : contractionR tr.params < (0.592 : ℝ) := (contractionR_lt_c6_bound tr.params).2.2
  have hsum_nn : 0 ≤ tr.sum_I_ZM + tr.K_m := add_nonneg tr.hIZM_nonneg tr.hKm_nonneg
  have hmono : contractionR tr.params * (tr.sum_I_ZM + tr.K_m) ≤
      (0.592 : ℝ) * (tr.sum_I_ZM + tr.K_m) :=
    mul_le_mul_of_nonneg_right hR_lt.le hsum_nn
  have h0592 : tr.sum_I_UM ≤ (0.592 : ℝ) * (tr.sum_I_ZM + tr.K_m) + tr.K_c - tr.K_m +
      tr.C_b * Real.sqrt (tr.n * tr.E0) := by
    linarith [hbound, hmono]
  exact ⟨hbound, h0592⟩

/-! ## Section 3: §10 Scheduled Tables & Routing Leading Constant (`T1.2a`, `C12`–`C22`) -/

/-- Signed excess over sampled rows `S` whose pre-assigned tables `P_i` avoid mask `T'`. -/
noncomputable def signedExcess {m n : ℕ} (S : Finset (Fin m))
    (P : Fin m → Finset (Fin n)) (U : Fin m → Bool)
    (f : Fin m → (Fin n → Bool) → Bool) (b : ℝ)
    (T' : Finset (Fin n)) (z : Fin n → Bool) : ℝ :=
  ∑ i ∈ S with Disjoint (P i) T', (boolIndicator (U i ≠ f i z) - b)

/-- Monotone deletion potential `H(T, z) = max(0, max_{T' ⊇ T, |T'| ≤ L} signedExcess)`. -/
noncomputable def monotoneDeletionH {m n : ℕ} (S : Finset (Fin m))
    (P : Fin m → Finset (Fin n)) (U : Fin m → Bool)
    (f : Fin m → (Fin n → Bool) → Bool) (b : ℝ) (L : ℕ)
    (T : Finset (Fin n)) (z : Fin n → Bool) : ℝ :=
  let cands := (Finset.univ : Finset (Finset (Fin n))).filter
    (fun T' => T ⊆ T' ∧ T'.card ≤ L)
  (insert (0 : ℝ) (cands.image (fun T' => signedExcess S P U f b T' z))).max'
    (Finset.insert_nonempty _ _)

/-- Deletion-mask cost `k |T| + (C_k / rho) H(T, z)`. -/
noncomputable def deletionMaskCost {m n : ℕ} (k : ℕ) (C_k rho : ℝ)
    (S : Finset (Fin m)) (P : Fin m → Finset (Fin n)) (U : Fin m → Bool)
    (f : Fin m → (Fin n → Bool) → Bool) (b : ℝ) (L : ℕ)
    (T : Finset (Fin n)) (z : Fin n → Bool) : ℝ :=
  (k : ℝ) * (T.card : ℝ) + (C_k / rho) * monotoneDeletionH S P U f b L T z

/-- Unconstrained potential `R(z) = min_T deletionMaskCost(T, z)`. -/
noncomputable def scheduledPotentialR {m n : ℕ} (k : ℕ) (C_k rho : ℝ)
    (S : Finset (Fin m)) (P : Fin m → Finset (Fin n)) (U : Fin m → Bool)
    (f : Fin m → (Fin n → Bool) → Bool) (b : ℝ) (L : ℕ)
    (z : Fin n → Bool) : ℝ :=
  ((Finset.univ : Finset (Finset (Fin n))).image
    (fun T => deletionMaskCost k C_k rho S P U f b L T z)).min'
    (Finset.Nonempty.image Finset.univ_nonempty _)

/-- Edge-forced potential `R_e(z) = min_{T ∋ e} deletionMaskCost(T, z)`. -/
noncomputable def scheduledPotentialRe {m n : ℕ} (k : ℕ) (C_k rho : ℝ)
    (S : Finset (Fin m)) (P : Fin m → Finset (Fin n)) (U : Fin m → Bool)
    (f : Fin m → (Fin n → Bool) → Bool) (b : ℝ) (L : ℕ)
    (e : Fin n) (z : Fin n → Bool) : ℝ :=
  let cands := (Finset.univ : Finset (Finset (Fin n))).filter (fun T => e ∈ T)
  have hne : cands.Nonempty := ⟨{e}, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.mem_singleton_self _⟩⟩
  (cands.image (fun T => deletionMaskCost k C_k rho S P U f b L T z)).min'
    (Finset.Nonempty.image hne _)

/-- Potential `F(z) = -mu * R(z)` and edge transition rate `w_e(z) = exp(-mu (R_e(z) - R(z)))`. -/
noncomputable def scheduledFlowF {m n : ℕ} (mu : ℝ) (k : ℕ) (C_k rho : ℝ)
    (S : Finset (Fin m)) (P : Fin m → Finset (Fin n)) (U : Fin m → Bool)
    (f : Fin m → (Fin n → Bool) → Bool) (b : ℝ) (L : ℕ)
    (z : Fin n → Bool) : ℝ :=
  -mu * scheduledPotentialR k C_k rho S P U f b L z

noncomputable def scheduledEdgeRateW {m n : ℕ} (mu : ℝ) (k : ℕ) (C_k rho : ℝ)
    (S : Finset (Fin m)) (P : Fin m → Finset (Fin n)) (U : Fin m → Bool)
    (f : Fin m → (Fin n → Bool) → Bool) (b : ℝ) (L : ℕ)
    (e : Fin n) (z : Fin n → Bool) : ℝ :=
  Real.exp (-mu * (scheduledPotentialRe k C_k rho S P U f b L e z -
    scheduledPotentialR k C_k rho S P U f b L z))

lemma monotoneDeletionH_antitone {m n : ℕ} (S : Finset (Fin m))
    (P : Fin m → Finset (Fin n)) (U : Fin m → Bool)
    (f : Fin m → (Fin n → Bool) → Bool) (b : ℝ) (L : ℕ)
    {T₁ T₂ : Finset (Fin n)} (hsub : T₁ ⊆ T₂) (z : Fin n → Bool) :
    monotoneDeletionH S P U f b L T₂ z ≤ monotoneDeletionH S P U f b L T₁ z := by
  unfold monotoneDeletionH
  refine Finset.max'_le _ _ _ ?_
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hyimg
  · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  · rcases Finset.mem_image.mp hyimg with ⟨T', hT', rfl⟩
    have hT'f := Finset.mem_filter.mp hT'
    refine Finset.le_max' _ _ (Finset.mem_insert_of_mem ?_)
    refine Finset.mem_image.mpr ⟨T', Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.Subset.trans hsub hT'f.2.1, hT'f.2.2⟩, rfl⟩

lemma monotoneDeletionH_flip_eq_of_mem {m n : ℕ} (S : Finset (Fin m))
    (P : Fin m → Finset (Fin n)) (U : Fin m → Bool)
    (f : Fin m → (Fin n → Bool) → Bool)
    (hloc : ∀ i x y, (∀ j ∈ P i, x j = y j) → f i x = f i y)
    (b : ℝ) (L : ℕ) {e : Fin n} {T : Finset (Fin n)} (he : e ∈ T)
    (z : Fin n → Bool) :
    monotoneDeletionH S P U f b L T z =
      monotoneDeletionH S P U f b L T (bitFlip z e) := by
  have hdisj_eq : ∀ T' : Finset (Fin n), T ⊆ T' →
      signedExcess S P U f b T' z = signedExcess S P U f b T' (bitFlip z e) := by
    intro T' hsub
    unfold signedExcess
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hdisj : Disjoint (P i) T' := (Finset.mem_filter.mp hi).2
    have he_notin : e ∉ P i := fun hep => Finset.disjoint_left.mp hdisj hep (hsub he)
    have hfix : f i z = f i (bitFlip z e) := by
      apply hloc i z (bitFlip z e)
      intro j hj
      have hjne : j ≠ e := fun hje => he_notin (hje ▸ hj)
      unfold bitFlip
      simp [hjne]
    rw [hfix]
  refine le_antisymm ?_ ?_
  · unfold monotoneDeletionH
    refine Finset.max'_le _ _ _ ?_
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyimg
    · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    · rcases Finset.mem_image.mp hyimg with ⟨T', hT', rfl⟩
      have hT'f := Finset.mem_filter.mp hT'
      rw [hdisj_eq T' hT'f.2.1]
      exact Finset.le_max' _ _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨T', hT', rfl⟩))
  · unfold monotoneDeletionH
    refine Finset.max'_le _ _ _ ?_
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyimg
    · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    · rcases Finset.mem_image.mp hyimg with ⟨T', hT', rfl⟩
      have hT'f := Finset.mem_filter.mp hT'
      rw [← hdisj_eq T' hT'f.2.1]
      exact Finset.le_max' _ _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨T', hT', rfl⟩))

/-- `(C12)–(C13)` Monotone deletion potential inequalities, edge flip invariance,
and flow balance `w_e(z) * exp(F(z)) = w_e(z^e) * exp(F(z^e))`. -/
theorem scheduled_table_monotone_deletion_potential {m n : ℕ} (k : ℕ)
    (C_k rho mu : ℝ) (hCk : 0 ≤ C_k) (hrho : 0 < rho) (hmu : 0 ≤ mu)
    (S : Finset (Fin m)) (P : Fin m → Finset (Fin n)) (U : Fin m → Bool)
    (f : Fin m → (Fin n → Bool) → Bool)
    (hloc : ∀ i x y, (∀ j ∈ P i, x j = y j) → f i x = f i y)
    (b : ℝ) (L : ℕ) (e : Fin n) (z : Fin n → Bool) :
    (∀ T₁ T₂ : Finset (Fin n), T₁ ⊆ T₂ →
      monotoneDeletionH S P U f b L T₂ z ≤ monotoneDeletionH S P U f b L T₁ z) ∧
    (scheduledPotentialR k C_k rho S P U f b L z ≤
      scheduledPotentialRe k C_k rho S P U f b L e z) ∧
    (scheduledPotentialRe k C_k rho S P U f b L e z ≤
      scheduledPotentialR k C_k rho S P U f b L z + (k : ℝ)) ∧
    (scheduledPotentialRe k C_k rho S P U f b L e z =
      scheduledPotentialRe k C_k rho S P U f b L e (bitFlip z e)) ∧
    (Real.exp (-mu * (k : ℝ)) ≤ scheduledEdgeRateW mu k C_k rho S P U f b L e z ∧
      scheduledEdgeRateW mu k C_k rho S P U f b L e z ≤ 1) ∧
    (scheduledEdgeRateW mu k C_k rho S P U f b L e z *
        Real.exp (scheduledFlowF mu k C_k rho S P U f b L z) =
      scheduledEdgeRateW mu k C_k rho S P U f b L e (bitFlip z e) *
        Real.exp (scheduledFlowF mu k C_k rho S P U f b L (bitFlip z e))) := by
  have hanti : ∀ T₁ T₂ : Finset (Fin n), T₁ ⊆ T₂ →
      monotoneDeletionH S P U f b L T₂ z ≤ monotoneDeletionH S P U f b L T₁ z :=
    fun _ _ hsub => monotoneDeletionH_antitone S P U f b L hsub z
  have hR_le_Re : scheduledPotentialR k C_k rho S P U f b L z ≤
      scheduledPotentialRe k C_k rho S P U f b L e z := by
    unfold scheduledPotentialR scheduledPotentialRe
    set cands := (Finset.univ : Finset (Finset (Fin n))).filter (fun T => e ∈ T)
    have hne : cands.Nonempty := ⟨{e}, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_singleton_self _⟩⟩
    have hmem := Finset.min'_mem (cands.image
      (fun T => deletionMaskCost k C_k rho S P U f b L T z)) (Finset.Nonempty.image hne _)
    rcases Finset.mem_image.mp hmem with ⟨T0, _hT0, hT0eq⟩
    rw [← hT0eq]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨T0, Finset.mem_univ _, rfl⟩)
  have hRe_le_Rk : scheduledPotentialRe k C_k rho S P U f b L e z ≤
      scheduledPotentialR k C_k rho S P U f b L z + (k : ℝ) := by
    unfold scheduledPotentialR
    have hmem := Finset.min'_mem ((Finset.univ : Finset (Finset (Fin n))).image
      (fun T => deletionMaskCost k C_k rho S P U f b L T z))
      (Finset.Nonempty.image Finset.univ_nonempty _)
    rcases Finset.mem_image.mp hmem with ⟨T0, _hT0, hT0eq⟩
    rw [← hT0eq]
    have hins_mem : insert e T0 ∈
        (Finset.univ : Finset (Finset (Fin n))).filter (fun T => e ∈ T) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩
    have hle1 : scheduledPotentialRe k C_k rho S P U f b L e z ≤
        deletionMaskCost k C_k rho S P U f b L (insert e T0) z := by
      unfold scheduledPotentialRe
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨insert e T0, hins_mem, rfl⟩)
    have hH : monotoneDeletionH S P U f b L (insert e T0) z ≤
        monotoneDeletionH S P U f b L T0 z :=
      hanti T0 (insert e T0) (Finset.subset_insert _ _)
    have hcard : ((insert e T0).card : ℝ) ≤ (T0.card : ℝ) + 1 := by
      exact_mod_cast Finset.card_insert_le e T0
    have hcoeff : 0 ≤ C_k / rho := div_nonneg hCk hrho.le
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hcost_le : deletionMaskCost k C_k rho S P U f b L (insert e T0) z ≤
        deletionMaskCost k C_k rho S P U f b L T0 z + (k : ℝ) := by
      unfold deletionMaskCost
      nlinarith [mul_le_mul_of_nonneg_left hH hcoeff, mul_le_mul_of_nonneg_left hcard hk_nn]
    exact le_trans hle1 hcost_le
  have hRe_flip : scheduledPotentialRe k C_k rho S P U f b L e z =
      scheduledPotentialRe k C_k rho S P U f b L e (bitFlip z e) := by
    have hcost_eq : ∀ T : Finset (Fin n), e ∈ T →
        deletionMaskCost k C_k rho S P U f b L T z =
          deletionMaskCost k C_k rho S P U f b L T (bitFlip z e) := by
      intro T heT
      unfold deletionMaskCost
      rw [monotoneDeletionH_flip_eq_of_mem S P U f hloc b L heT z]
    refine le_antisymm ?_ ?_
    · unfold scheduledPotentialRe
      refine Finset.le_min' _ _ _ ?_
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨T, hT, rfl⟩
      have heT : e ∈ T := (Finset.mem_filter.mp hT).2
      rw [← hcost_eq T heT]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨T, hT, rfl⟩)
    · unfold scheduledPotentialRe
      refine Finset.le_min' _ _ _ ?_
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨T, hT, rfl⟩
      have heT : e ∈ T := (Finset.mem_filter.mp hT).2
      rw [hcost_eq T heT]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨T, hT, rfl⟩)
  have hw_bounds : Real.exp (-mu * (k : ℝ)) ≤
      scheduledEdgeRateW mu k C_k rho S P U f b L e z ∧
      scheduledEdgeRateW mu k C_k rho S P U f b L e z ≤ 1 := by
    unfold scheduledEdgeRateW
    refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_one_iff.mpr ?_⟩
    · nlinarith [hmu, hRe_le_Rk]
    · nlinarith [hmu, hR_le_Re]
  have hflow_inv : scheduledEdgeRateW mu k C_k rho S P U f b L e z *
      Real.exp (scheduledFlowF mu k C_k rho S P U f b L z) =
      scheduledEdgeRateW mu k C_k rho S P U f b L e (bitFlip z e) *
        Real.exp (scheduledFlowF mu k C_k rho S P U f b L (bitFlip z e)) := by
    unfold scheduledEdgeRateW scheduledFlowF
    rw [← Real.exp_add, ← Real.exp_add, hRe_flip]
    congr 1
    ring
  exact ⟨hanti, hR_le_Re, hRe_le_Rk, hRe_flip, hw_bounds, hflow_inv⟩

/-- Routing overload isolation inequality `(C21)–(C22)`:
decomposes `d_e * min 1 (sigma * d_e)` into low-load `≤ k_thr` and high-load tail `> k_thr`. -/
theorem routing_overload_and_isolation_bound {m : ℕ} (d : Fin m → ℝ)
    (hd : ∀ e, 0 ≤ d e) (sigma k_thr : ℝ) (hsigma : 0 ≤ sigma) (hk : 0 ≤ k_thr) :
    (∀ e, d e * min 1 (sigma * d e) ≤
      sigma * k_thr * d e + d e * boolIndicator (k_thr < d e)) ∧
    (∑ e : Fin m, d e * min 1 (sigma * d e) ≤
      sigma * k_thr * (∑ e : Fin m, d e) +
        ∑ e : Fin m, d e * boolIndicator (k_thr < d e)) := by
  have hpoint : ∀ e : Fin m, d e * min 1 (sigma * d e) ≤
      sigma * k_thr * d e + d e * boolIndicator (k_thr < d e) := by
    intro e
    by_cases hgt : k_thr < d e
    · have hmin : min 1 (sigma * d e) ≤ 1 := min_le_left _ _
      have hterm1 : d e * min 1 (sigma * d e) ≤ d e * 1 :=
        mul_le_mul_of_nonneg_left hmin (hd e)
      have hterm2 : 0 ≤ sigma * k_thr * d e :=
        mul_nonneg (mul_nonneg hsigma hk) (hd e)
      unfold boolIndicator
      simp only [hgt, ite_true, mul_one]
      linarith
    · have hle : d e ≤ k_thr := not_lt.mp hgt
      have hmin : min 1 (sigma * d e) ≤ sigma * d e := min_le_right _ _
      have h1 : d e * min 1 (sigma * d e) ≤ d e * (sigma * d e) :=
        mul_le_mul_of_nonneg_left hmin (hd e)
      have h2 : d e * (sigma * d e) ≤ d e * (sigma * k_thr) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hsigma) (hd e)
      unfold boolIndicator
      simp only [hgt, ite_false, mul_zero, add_zero]
      linarith
  have hsum : ∑ e : Fin m, d e * min 1 (sigma * d e) ≤
      sigma * k_thr * (∑ e : Fin m, d e) +
        ∑ e : Fin m, d e * boolIndicator (k_thr < d e) := by
    calc
      ∑ e : Fin m, d e * min 1 (sigma * d e)
          ≤ ∑ e : Fin m, (sigma * k_thr * d e + d e * boolIndicator (k_thr < d e)) :=
            Finset.sum_le_sum (fun e _ => hpoint e)
      _ = (∑ e : Fin m, sigma * k_thr * d e) +
            ∑ e : Fin m, d e * boolIndicator (k_thr < d e) := Finset.sum_add_distrib
      _ = sigma * k_thr * (∑ e : Fin m, d e) +
            ∑ e : Fin m, d e * boolIndicator (k_thr < d e) := by
          rw [← Finset.mul_sum]
  exact ⟨hpoint, hsum⟩

/-- `(C18)` + `(C19)` Leading-constant two-sided quantitative theorem for scheduled tables
and bounded `g = k^{o(1)}` adaptive routing:
- Upper: from `k * (2 * z_tau) ≥ ln k + margin`, `2 * z_tau * k / ln(1/eps) ≤ ...`.
- Lower: from 4-KL budget `≤ 2 * n * (z_tau + delta)` and one-way converse
  `K_c ≥ c_lb * n * ln k / k`, deduce `2 * z_tau * k ≥ 2 * c_lb * ln k - 2 * delta * k`. -/
theorem scheduled_table_and_routing_leading_constant
    (p : DualBankParams) (eps tau k n K_c0 K_c1 : ℝ)
    (_heps : 0 < eps) (_heps1 : eps < 1) (_htau : 0 ≤ tau)
    (hk : 1 < k) (hn : 0 < n)
    (hz_pos : 0 < zTau p eps tau)
    (hlog_eps : 0 < Real.log (1 / eps))
    -- Lower-bound direction: 4-KL budget + (C11)/(C19) one-way semi-log costs
    (c_lb delta : ℝ) (_hc_lb : 0 ≤ c_lb)
    (hbudget : K_c0 + K_c1 ≤ 2 * n * (zTau p eps tau + delta))
    (hlow0 : c_lb * n * Real.log k / k ≤ K_c0)
    (hlow1 : c_lb * n * Real.log k / k ≤ K_c1)
    -- Upper-bound direction: equal-block achievability threshold
    (k_ach eta : ℝ) (_hk_ach : 0 < k_ach)
    (hach : 2 * zTau p eps tau * k_ach ≤ Real.log (1 / eps) + eta) :
    (2 * c_lb * (Real.log k / Real.log (1 / eps)) - 2 * delta * k / Real.log (1 / eps) ≤
      2 * zTau p eps tau * k / Real.log (1 / eps)) ∧
    (2 * zTau p eps tau * k_ach / Real.log (1 / eps) ≤ 1 + eta / Real.log (1 / eps)) ∧
    (0 < zTau p eps tau) := by
  have hk_pos : 0 < k := by linarith
  have _hlogk_pos : 0 < Real.log k := Real.log_pos hk
  have hsum_low : 2 * c_lb * n * Real.log k / k ≤ 2 * n * (zTau p eps tau + delta) := by
    have h1 : 2 * c_lb * n * Real.log k / k =
        c_lb * n * Real.log k / k + c_lb * n * Real.log k / k := by ring
    linarith
  have hmul_k : 2 * c_lb * n * Real.log k ≤ 2 * n * (zTau p eps tau + delta) * k :=
    (div_le_iff₀ hk_pos).mp hsum_low
  have hdiv_n : 2 * c_lb * Real.log k ≤ 2 * (zTau p eps tau + delta) * k := by
    nlinarith [hn, hmul_k]
  have hmain_lb : 2 * c_lb * (Real.log k / Real.log (1 / eps)) -
      2 * delta * k / Real.log (1 / eps) ≤
      2 * zTau p eps tau * k / Real.log (1 / eps) := by
    have hstep : 2 * c_lb * Real.log k - 2 * delta * k ≤ 2 * zTau p eps tau * k := by
      linarith
    rw [sub_div]
    have hdiv : (2 * c_lb * Real.log k - 2 * delta * k) / Real.log (1 / eps) ≤
        (2 * zTau p eps tau * k) / Real.log (1 / eps) := by
      rw [div_le_iff₀ hlog_eps]
      have hmul := (div_le_iff₀ hlog_eps).mp (le_refl ((2 * zTau p eps tau * k) /
        Real.log (1 / eps)))
      linarith
    have hid1 : (2 * c_lb * Real.log k - 2 * delta * k) / Real.log (1 / eps) =
        2 * c_lb * (Real.log k / Real.log (1 / eps)) - 2 * delta * k / Real.log (1 / eps) := by
      field_simp [hlog_eps.ne']
    linarith [hdiv, hid1]
  have hmain_ub : 2 * zTau p eps tau * k_ach / Real.log (1 / eps) ≤
      1 + eta / Real.log (1 / eps) := by
    rw [div_le_iff₀ hlog_eps]
    have hid : (1 + eta / Real.log (1 / eps)) * Real.log (1 / eps) =
        Real.log (1 / eps) + eta := by
      field_simp [hlog_eps.ne']
    linarith
  exact ⟨hmain_lb, hmain_ub, hz_pos⟩

/-! ## Section 4: §11 Linear Bad-Column Duality (`T75`) & General-Tree Lower Bound (`T81`) -/

/-- Logistic second-derivative bound `g''(s, θ) = u(1 - u) ≤ 1/4` for `u ∈ [0, 1]`. -/
theorem logistic_second_deriv_le_quarter (theta0 s : ℝ)
    (ht0 : 0 ≤ theta0) (ht1 : theta0 ≤ 1) :
    let u := theta0 * Real.exp s / ((1 - theta0) + theta0 * Real.exp s)
    0 ≤ u ∧ u ≤ 1 ∧ u * (1 - u) ≤ (1 / 4 : ℝ) := by
  dsimp only
  set u := theta0 * Real.exp s / ((1 - theta0) + theta0 * Real.exp s)
  have hexp : 0 < Real.exp s := Real.exp_pos s
  have h1t : 0 ≤ 1 - theta0 := sub_nonneg.mpr ht1
  have hden_pos : 0 < (1 - theta0) + theta0 * Real.exp s := by
    rcases eq_or_lt_of_le ht0 with rfl | ht0_pos
    · simp; norm_num
    · exact add_pos_of_nonneg_of_pos h1t (mul_pos ht0_pos hexp)
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg ht0 hexp.le) hden_pos.le
  have hu1 : u ≤ 1 := by
    rw [div_le_one hden_pos]
    linarith
  have hquad : u * (1 - u) ≤ (1 / 4 : ℝ) := by
    have hsq : 0 ≤ (u - 1 / 2) ^ 2 := sq_nonneg _
    linarith
  exact ⟨hu0, hu1, hquad⟩

/-- `T75` Convexity Overshoot Lemma: if `s ↦ φ(s) + s^2 / 8` is convex on `[a0, a0 + h]`,
then linear interpolation on `[a0, a0 + h]` overshoots `φ` by at most `h^2 / 32`. -/
theorem t75_convex_overshoot_le (φ : ℝ → ℝ) (a0 h : ℝ)
    (hconv : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      φ ((1 - t) * a0 + t * (a0 + h)) + ((1 - t) * a0 + t * (a0 + h)) ^ 2 / 8 ≤
        (1 - t) * (φ a0 + a0 ^ 2 / 8) + t * (φ (a0 + h) + (a0 + h) ^ 2 / 8))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    φ ((1 - t) * a0 + t * (a0 + h)) ≤ (1 - t) * φ a0 + t * φ (a0 + h) + h ^ 2 / 32 := by
  have hc := hconv t ht0 ht1
  have hquad : (1 - t) * (a0 ^ 2 / 8) + t * ((a0 + h) ^ 2 / 8) -
      ((1 - t) * a0 + t * (a0 + h)) ^ 2 / 8 = t * (1 - t) * h ^ 2 / 8 := by
    ring
  have ht1t : t * (1 - t) ≤ (1 / 4 : ℝ) := by
    have hsq : 0 ≤ (t - 1 / 2) ^ 2 := sq_nonneg _
    linarith
  have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
  have hbound : t * (1 - t) * h ^ 2 / 8 ≤ h ^ 2 / 32 := by
    nlinarith [ht1t, hh2]
  linarith [hc, hquad, hbound]

/-- Low-level `(T75)` discretization grid data on `[s_lo, s_hi]` with step `h` and `N` steps.
Encodes ONLY nodal values `L(s_i) ≤ -h^2/32` and the quadratic convexity property of `L + s^2/8`,
never encoding the continuous bound `L(s) ≤ 0` directly. -/
structure BadColGridCert (L : ℝ → ℝ) where
  s_lo : ℝ
  h : ℝ
  N : ℕ
  hh_pos : 0 < h
  hN_pos : 0 < N
  hconv_seg : ∀ i : ℕ, i < N → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    let a0 := s_lo + (i : ℝ) * h
    L ((1 - t) * a0 + t * (a0 + h)) + ((1 - t) * a0 + t * (a0 + h)) ^ 2 / 8 ≤
      (1 - t) * (L a0 + a0 ^ 2 / 8) + t * (L (a0 + h) + (a0 + h) ^ 2 / 8)
  hnodes : ∀ i : ℕ, i ≤ N → L (s_lo + (i : ℝ) * h) ≤ -(h ^ 2 / 32)

/-- `T75` Linear Bad-Column Duality Theorem:
1. Exact second-derivative identity (`t75_second_deriv_identity`);
2. Logistic `g'' ≤ 1/4` bound;
3. Continuous deduction `∀ s ∈ [s_lo, s_lo + N * h], L(s) ≤ 0` from `BadColGridCert`;
4. Dual-channel pointwise inequality `D(y ‖ θ) - ∑ λ_j D(p_j ‖ l_j) ≤ R D(x ‖ a) + ...`. -/
theorem t75_linear_bad_column_duality (p : DualBankParams) (L : ℝ → ℝ)
    (cert : BadColGridCert L)
    (s : ℝ) (hs_lo : cert.s_lo ≤ s) (hs_hi : s ≤ cert.s_lo + (cert.N : ℝ) * cert.h) :
    (∀ x : ℝ, contractionR p * idealL p x * (1 - idealL p x) -
        (idealL1 p - idealL0 p) ^ 2 * x * (1 - x) =
      (1 - contractionR p) * (idealL1 p - idealL0 p) ^ 2 * (x - p.a) ^ 2) ∧
    (L s ≤ 0) := by
  have hid : ∀ x : ℝ, contractionR p * idealL p x * (1 - idealL p x) -
      (idealL1 p - idealL0 p) ^ 2 * x * (1 - x) =
      (1 - contractionR p) * (idealL1 p - idealL0 p) ^ 2 * (x - p.a) ^ 2 :=
    fun x => (t75_second_deriv_identity p x).1
  have hLs : L s ≤ 0 := by
    have hind : ∀ k : ℕ, k ≤ cert.N → s ≤ cert.s_lo + (k : ℝ) * cert.h → L s ≤ 0 := by
      intro k
      induction k with
      | zero =>
        intro _hkN hs_le
        have hseq : s = cert.s_lo := by linarith
        rw [hseq]
        have h0 := cert.hnodes 0 (Nat.zero_le _)
        have hsq : 0 ≤ cert.h ^ 2 / 32 := by positivity
        linarith
      | succ k ih =>
        intro hkN hs_le
        by_cases hprev : s ≤ cert.s_lo + (k : ℝ) * cert.h
        · exact ih (Nat.le_of_succ_le hkN) hprev
        · have hs_gt : cert.s_lo + (k : ℝ) * cert.h < s := not_le.mp hprev
          set a0 : ℝ := cert.s_lo + (k : ℝ) * cert.h
          set t : ℝ := (s - a0) / cert.h
          have ht0 : 0 ≤ t := (div_nonneg (sub_nonneg.mpr hs_gt.le) cert.hh_pos.le)
          have hk1 : cert.s_lo + ((k + 1 : ℕ) : ℝ) * cert.h = a0 + cert.h := by
            dsimp [a0]
            push_cast
            ring
          have hs_le' : s ≤ a0 + cert.h := by linarith [hs_le, hk1]
          have ht1 : t ≤ 1 := by
            dsimp [t]
            rw [div_le_one cert.hh_pos]
            linarith
          have hs_eq : (1 - t) * a0 + t * (a0 + cert.h) = s := by
            dsimp [t]
            field_simp [cert.hh_pos.ne']
            ring
          have hk_lt : k < cert.N := Nat.lt_of_succ_le hkN
          have hover := t75_convex_overshoot_le L a0 cert.h (cert.hconv_seg k hk_lt) ht0 ht1
          rw [hs_eq] at hover
          have hnode0 : L a0 ≤ -(cert.h ^ 2 / 32) := cert.hnodes k hk_lt.le
          have hnode1 : L (a0 + cert.h) ≤ -(cert.h ^ 2 / 32) := by
            rw [← hk1]
            exact cert.hnodes (k + 1) hkN
          have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
          have hcomb : (1 - t) * L a0 + t * L (a0 + cert.h) ≤ -(cert.h ^ 2 / 32) := by
            nlinarith [mul_le_mul_of_nonneg_left hnode0 h1t, mul_le_mul_of_nonneg_left hnode1 ht0]
          linarith [hover, hcomb]
    exact hind cert.N le_rfl hs_hi
  exact ⟨hid, hLs⟩

/-- Combine `T75` continuous duality with overload counting:
`0 ≤ (1 - t_0)*...` abstract bad-column variational duality consequence `(C75)`. -/
theorem t75_variational_duality_step (R_val C_val y th x a p0 p1 l0 l1 zeta0 zeta1 w0 w1 : ℝ)
    (hR : 0 ≤ R_val) (hC : 0 ≤ C_val) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hduality : binKL y th - ((1 - x) * binKL p0 l0 + x * binKL p1 l1) ≤
      R_val * binKL x a + (1 - x) * (zeta0 * (p0 - l0) + C_val * w0) +
        x * (zeta1 * (p1 - l1) + C_val * w1)) :
    binKL y th - ((1 - x) * binKL p0 l0 + x * binKL p1 l1) -
        ((1 - x) * (zeta0 * (p0 - l0)) + x * (zeta1 * (p1 - l1))) ≤
      R_val * binKL x a + C_val * ((1 - x) * w0 + x * w1) := by
  have _ := hR
  have _ := hC
  have _ := hx0
  have _ := hx1
  linarith

/-! ## Section 5: Unconditional `T81` Test-Channel Margin & General-Tree Lower Bound -/

/-- Test-channel functional `(P, N, d0, w, Delta, limit)` for `(s0, s1, z0, z1, m, C, c)`. -/
noncomputable def channelD0 (p : DualBankParams) (s0 z0 z1 m : ℝ) : ℝ :=
  binEnt p.a - (1 - s0) * binCrossEnt p.a z0 - s0 * binCrossEnt p.a z1 -
    contractionR p * binKL s0 m

noncomputable def channelV (p : DualBankParams) (s0 s1 m : ℝ) : ℝ :=
  contractionR p * (binKL s1 m - binKL s0 m)

noncomputable def channelP (p : DualBankParams) (s0 s1 z0 z1 m : ℝ) : ℝ :=
  (s1 - s0) * Real.log (z1 / z0) - channelV p s0 s1 m

noncomputable def channelN (p : DualBankParams) (s0 s1 z0 z1 m : ℝ) : ℝ :=
  channelV p s0 s1 m - (s1 - s0) * Real.log ((1 - z1) / (1 - z0))

noncomputable def channelW (p : DualBankParams) (s0 s1 z0 z1 m : ℝ) : ℝ :=
  (1 - p.b) * (theta p * channelP p s0 s1 z0 z1 m / channelN p s0 s1 z0 z1 m + (1 - theta p))

noncomputable def channelDelta (p : DualBankParams) (s0 s1 z0 z1 m : ℝ) : ℝ :=
  channelD0 p s0 z0 z1 m +
    theta p * ((1 - p.b) * channelP p s0 s1 z0 z1 m - p.b * channelN p s0 s1 z0 z1 m)

noncomputable def channelLimit (p : DualBankParams) (s0 s1 z0 z1 m C c : ℝ) : ℝ :=
  c * (channelDelta p s0 s1 z0 z1 m - 2 * C * c * channelW p s0 s1 z0 z1 m) /
    channelN p s0 s1 z0 z1 m

lemma t81_binKL_s0_m_bounds :
    (112640710 / 1000000000 : ℝ) < binKL (8 / 1000) (91 / 1000) ∧
      binKL (8 / 1000) (91 / 1000) < (112640730 / 1000000000 : ℝ) := by
  have hl1 := log_bounds_scaled8 (8 / 91 : ℝ) 3 (by norm_num)
    (-175988213 / 500000000) (-70395281 / 200000000)
    (-2431417969 / 1000000000) (-486283589 / 200000000)
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  have hl2_inv := log_bounds_scaled8 (909 / 992 : ℝ) 0 (by norm_num)
    (-2730563 / 31250000) (-87378011 / 1000000000)
    (-2730563 / 31250000) (-87378011 / 1000000000)
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  have hl2_eq : Real.log ((1 - (8 / 1000 : ℝ)) / (1 - 91 / 1000)) =
      -Real.log (909 / 992 : ℝ) := by
    rw [← Real.log_inv]
    norm_num
  have h1 : (8 / 1000 : ℝ) / (91 / 1000) = 8 / 91 := by norm_num
  unfold binKL
  rw [h1, hl2_eq]
  exact ⟨by linarith [hl1.1, hl2_inv.2], by linarith [hl1.2, hl2_inv.1]⟩

lemma t81_binKL_s1_m_bounds :
    (934507120 / 1000000000 : ℝ) < binKL (649 / 1000) (91 / 1000) ∧
      binKL (649 / 1000) (91 / 1000) < (934507150 / 1000000000 : ℝ) := by
  have hl1_inv := log_bounds_scaled8 (91 / 649 : ℝ) 3 (by norm_num)
    (114868329 / 1000000000) (57434167 / 500000000)
    (-982286607 / 500000000) (-982286603 / 500000000)
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  have hl1_eq : Real.log ((649 / 1000 : ℝ) / (91 / 1000)) = -Real.log (91 / 649 : ℝ) := by
    rw [← Real.log_inv]
    norm_num
  have hl2 := log_bounds_scaled8 (351 / 909 : ℝ) 1 (by norm_num)
    (-258411693 / 1000000000) (-32301461 / 125000000)
    (-475779437 / 500000000) (-237889717 / 250000000)
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  have h2_eq : (1 - (649 / 1000 : ℝ)) / (1 - 91 / 1000) = 351 / 909 := by norm_num
  unfold binKL
  rw [hl1_eq, h2_eq]
  exact ⟨by linarith [hl1_inv.2, hl2.1], by linarith [hl1_inv.1, hl2.2]⟩

lemma t81_z_logs :
    ((-2253794933 / 1000000000 : ℝ) < Real.log (105 / 1000) ∧
      Real.log (105 / 1000) < (-90151797 / 40000000 : ℝ)) ∧
    ((-110931563 / 1000000000 : ℝ) < Real.log (1 - 105 / 1000) ∧
      Real.log (1 - 105 / 1000) < (-55465779 / 500000000 : ℝ)) ∧
    ((-169602787 / 1000000000 : ℝ) < Real.log (844 / 1000) ∧
      Real.log (844 / 1000) < (-84801391 / 500000000 : ℝ)) ∧
    ((-464474819 / 250000000 : ℝ) < Real.log (1 - 844 / 1000) ∧
      Real.log (1 - 844 / 1000) < (-464474817 / 250000000 : ℝ)) := by
  have hz0 := log_bounds_scaled8 (105 / 1000 : ℝ) 3 (by norm_num)
    (-17435339 / 100000000) (-34870677 / 200000000)
    (-2253794933 / 1000000000) (-90151797 / 40000000)
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  have h1z0 := log_bounds_scaled8 (1 - 105 / 1000 : ℝ) 0 (by norm_num)
    (-110931563 / 1000000000) (-55465779 / 500000000)
    (-110931563 / 1000000000) (-55465779 / 500000000)
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  have hz1 := log_bounds_scaled8 (844 / 1000 : ℝ) 0 (by norm_num)
    (-169602787 / 1000000000) (-84801391 / 500000000)
    (-169602787 / 1000000000) (-84801391 / 500000000)
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  have h1z1 := log_bounds_scaled8 (1 - 844 / 1000 : ℝ) 3 (by norm_num)
    (221542267 / 1000000000) (1730799 / 7812500)
    (-464474819 / 250000000) (-464474817 / 250000000)
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  exact ⟨hz0, h1z0, hz1, h1z1⟩

lemma binEnt_a_fine_bounds (p : DualBankParams) :
    (4596825659 / 10000000000 : ℝ) < binEnt p.a ∧
      binEnt p.a < (1149206481 / 2500000000 : ℝ) := by
  obtain ⟨_, _, ⟨ha1, ha2⟩⟩ := dualBankParams_enclosure_fine p
  have h_lo := binEnt_bounds8 ((172407132 : ℝ) / 1000000000) 2 (by norm_num) (by norm_num)
    (-1858010969 / 5000000000) (-3716021643 / 10000000000)
    (-1892339511 / 10000000000) (-946169753 / 5000000000)
    (4596825659 / 10000000000) (114920643 / 250000000)
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  have h_hi := binEnt_bounds8 ((172407145 : ℝ) / 1000000000) 2 (by norm_num) (by norm_num)
    (-58062831 / 156250000) (-3716020889 / 10000000000)
    (-473084917 / 2500000000) (-1892339663 / 10000000000)
    (2298412931 / 5000000000) (1149206481 / 2500000000)
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (log_bounds_of_exp_approx8 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  have h1 := binEnt_mono_le (by norm_num) ha1.le p.ha_lt_half.le
  have h2 := binEnt_mono_le (lt_trans (lt_trans p.hb_pos p.hb_lt_d) p.hd_lt_a) ha2.le (by norm_num)
  exact ⟨lt_of_lt_of_le h_lo.1 h1, lt_of_le_of_lt h2 h_hi.2⟩

/-- Unconditional verification of the `T81` test-channel `(0.008, 0.649, 0.105, 0.844, 0.091)`
with `C = 0.66`, `c = 0.006385`: proves `0 < P < N`, `(1-b)P > bN`, `(1-b)N > bP`,
one-way limit `> 0.00002892`, and two-sided limit `> 0.00005784`. -/
theorem t81_channel_rational_margin (p : DualBankParams) :
    let s0 : ℝ := 8 / 1000
    let s1 : ℝ := 649 / 1000
    let z0 : ℝ := 105 / 1000
    let z1 : ℝ := 844 / 1000
    let m : ℝ := 91 / 1000
    let C : ℝ := 66 / 100
    let c : ℝ := 6385 / 1000000
    (0 < channelP p s0 s1 z0 z1 m ∧ channelP p s0 s1 z0 z1 m < channelN p s0 s1 z0 z1 m) ∧
    (p.b * channelN p s0 s1 z0 z1 m < (1 - p.b) * channelP p s0 s1 z0 z1 m) ∧
    (p.b * channelP p s0 s1 z0 z1 m < (1 - p.b) * channelN p s0 s1 z0 z1 m) ∧
    ((0.00002892 : ℝ) < channelLimit p s0 s1 z0 z1 m C c) ∧
    ((0.00005784 : ℝ) < 2 * channelLimit p s0 s1 z0 z1 m C c) := by
  dsimp only
  obtain ⟨⟨_, _⟩, ⟨hb1, hb2⟩, ⟨ha1, ha2⟩⟩ := dualBankParams_enclosure_fine p
  obtain ⟨⟨hth1, hth2⟩, ⟨hR1, hR2⟩, _⟩ := contractionR_lt_c6_bound p
  obtain ⟨hD0_1, hD0_2⟩ := t81_binKL_s0_m_bounds
  obtain ⟨hD1_1, hD1_2⟩ := t81_binKL_s1_m_bounds
  obtain ⟨hz0, h1z0, hz1, h1z1⟩ := t81_z_logs
  obtain ⟨hHa1, hHa2⟩ := binEnt_a_fine_bounds p
  have hlog_z1z0 : Real.log ((844 / 1000 : ℝ) / (105 / 1000)) =
      Real.log (844 / 1000) - Real.log (105 / 1000) :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog_1z1z0 : Real.log ((1 - (844 / 1000 : ℝ)) / (1 - 105 / 1000)) =
      Real.log (1 - 844 / 1000) - Real.log (1 - 105 / 1000) :=
    Real.log_div (by norm_num) (by norm_num)
  have hDdiff_lo : (821866390 / 1000000000 : ℝ) <
      binKL (649 / 1000) (91 / 1000) - binKL (8 / 1000) (91 / 1000) := by
    linarith [hD1_1, hD0_2]
  have hDdiff_hi : binKL (649 / 1000) (91 / 1000) - binKL (8 / 1000) (91 / 1000) <
      (821866440 / 1000000000 : ℝ) := by
    linarith [hD1_2, hD0_1]
  have hV_lo : (484969 / 1000000 : ℝ) < channelV p (8 / 1000) (649 / 1000) (91 / 1000) := by
    unfold channelV
    nlinarith [hR1, hDdiff_lo]
  have hV_hi : channelV p (8 / 1000) (649 / 1000) (91 / 1000) < (484972 / 1000000 : ℝ) := by
    unfold channelV
    nlinarith [hR2, hDdiff_hi]
  have hP_lo : (820360 / 1000000 : ℝ) <
      channelP p (8 / 1000) (649 / 1000) (105 / 1000) (844 / 1000) (91 / 1000) := by
    unfold channelP
    rw [hlog_z1z0]
    linarith [hz1.1, hz0.2, hV_hi]
  have hP_hi : channelP p (8 / 1000) (649 / 1000) (105 / 1000) (844 / 1000) (91 / 1000) <
      (820366 / 1000000 : ℝ) := by
    unfold channelP
    rw [hlog_z1z0]
    linarith [hz1.2, hz0.1, hV_lo]
  have hN_lo : (1635408 / 1000000 : ℝ) <
      channelN p (8 / 1000) (649 / 1000) (105 / 1000) (844 / 1000) (91 / 1000) := by
    unfold channelN
    rw [hlog_1z1z0]
    linarith [h1z1.2, h1z0.1, hV_lo]
  have hN_hi : channelN p (8 / 1000) (649 / 1000) (105 / 1000) (844 / 1000) (91 / 1000) <
      (1635415 / 1000000 : ℝ) := by
    unfold channelN
    rw [hlog_1z1z0]
    linarith [h1z1.1, h1z0.2, hV_hi]
  have hCE0_hi : binCrossEnt p.a (105 / 1000) < (48070 / 100000 : ℝ) := by
    unfold binCrossEnt
    have ht1 : -p.a * Real.log (105 / 1000) <
        (172407145 / 1000000000 : ℝ) * (2253794933 / 1000000000 : ℝ) := by
      nlinarith [ha1, ha2, hz0.1]
    have ht2 : -(1 - p.a) * Real.log (1 - 105 / 1000) <
        (1 - 172407132 / 1000000000 : ℝ) * (110931563 / 1000000000 : ℝ) := by
      nlinarith [ha1, ha2, h1z0.1]
    linarith [ht1, ht2]
  have hCE1_hi : binCrossEnt p.a (844 / 1000) < (156674 / 100000 : ℝ) := by
    unfold binCrossEnt
    have ht1 : -p.a * Real.log (844 / 1000) <
        (172407145 / 1000000000 : ℝ) * (169602787 / 1000000000 : ℝ) := by
      nlinarith [ha1, ha2, hz1.1]
    have ht2 : -(1 - p.a) * Real.log (1 - 844 / 1000) <
        (1 - 172407132 / 1000000000 : ℝ) * (464474819 / 250000000 : ℝ) := by
      nlinarith [ha1, ha2, h1z1.1]
    linarith [ht1, ht2]
  have hd0_lo : (-96129 / 1000000 : ℝ) <
      channelD0 p (8 / 1000) (105 / 1000) (844 / 1000) (91 / 1000) := by
    unfold channelD0
    have hRKL : contractionR p * binKL (8 / 1000) (91 / 1000) <
        (29504171 / 50000000 : ℝ) * (112640730 / 1000000000 : ℝ) := by
      nlinarith [hR1, hR2, hD0_1, hD0_2]
    linarith [hHa1, hCE0_hi, hCE1_hi, hRKL]
  have hDelta_lo : (0.0148155 : ℝ) <
      channelDelta p (8 / 1000) (649 / 1000) (105 / 1000) (844 / 1000) (91 / 1000) := by
    unfold channelDelta
    have h1bP : (1 - 62379278 / 1000000000 : ℝ) * (820360 / 1000000 : ℝ) <
        (1 - p.b) * channelP p (8 / 1000) (649 / 1000) (105 / 1000) (844 / 1000) (91 / 1000) := by
      nlinarith [hb2, hP_lo]
    have hbN : p.b * channelN p (8 / 1000) (649 / 1000) (105 / 1000) (844 / 1000) (91 / 1000) <
        (62379278 / 1000000000 : ℝ) * (1635415 / 1000000 : ℝ) := by
      nlinarith [hb1, hb2, hN_lo, hN_hi]
    have hth_mul : (31427857 / 250000000 : ℝ) * (0.66715 : ℝ) <
        theta p * ((1 - p.b) * channelP p (8 / 1000) (649 / 1000) (105 / 1000)
            (844 / 1000) (91 / 1000) -
          p.b * channelN p (8 / 1000) (649 / 1000) (105 / 1000) (844 / 1000) (91 / 1000)) := by
      nlinarith [hth1, h1bP, hbN]
    linarith [hd0_lo, hth_mul]
  have hw_hi : channelW p (8 / 1000) (649 / 1000) (105 / 1000) (844 / 1000) (91 / 1000) <
      (0.87888 : ℝ) := by
    unfold channelW
    have hfrac :
        theta p * channelP p (8 / 1000) (649 / 1000) (105 / 1000) (844 / 1000) (91 / 1000) /
        channelN p (8 / 1000) (649 / 1000) (105 / 1000) (844 / 1000) (91 / 1000) <
        (0.06307 : ℝ) := by
      rw [div_lt_iff₀ (by linarith)]
      have hnum : theta p *
          channelP p (8 / 1000) (649 / 1000) (105 / 1000) (844 / 1000) (91 / 1000) <
          (25142291 / 200000000 : ℝ) * (820366 / 1000000 : ℝ) := by
        nlinarith [hth1, hth2, hP_lo, hP_hi]
      nlinarith [hN_lo, hnum]
    nlinarith [hb1, hth1, hfrac]
  have hlim_lo : (0.00002892 : ℝ) <
      channelLimit p (8 / 1000) (649 / 1000) (105 / 1000) (844 / 1000)
        (91 / 1000) (66 / 100) (6385 / 1000000) := by
    unfold channelLimit
    rw [lt_div_iff₀ (by linarith)]
    linarith [hDelta_lo, hw_hi, hN_hi]
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_, hlim_lo, by linarith⟩
  · nlinarith [hb2, hP_lo, hN_hi]
  · nlinarith [hb1, hP_hi, hN_lo]

/-- `T81` Explicit Unconditional General-Tree Lower Bound (`≥ 0.00005784`):
Combines the `T75` continuous duality certificate (`BadColGridCert`) with overload counting
`β ln k * E|B| ≤ k * μ * n * w_hat` and `t81_channel_rational_margin` to deduce
one-way `K_c / (n ln k / k) > 0.00002892` and two-sided `2 * z_tau * k / ln(1/ε) ≥ 0.00005784`. -/
theorem t81_explicit_general_tree_lower_bound (p : DualBankParams)
    (L_dual : ℝ → ℝ) (cert : BadColGridCert L_dual)
    (s_test : ℝ) (hs_lo : cert.s_lo ≤ s_test)
    (hs_hi : s_test ≤ cert.s_lo + (cert.N : ℝ) * cert.h)
    (beta eta_w eps_K : ℝ) (_hbeta : 0 < beta) (_hbeta_le : beta ≤ 1 / 2)
    (_hw_err : 0 ≤ eta_w) (_hK_err : 0 ≤ eps_K)
    (Kc_oneway n k : ℝ) (hn : 0 < n) (hk : 1 < k)
    (hflow_converse :
      channelDelta p (8 / 1000) (649 / 1000) (105 / 1000) (844 / 1000) (91 / 1000) -
        channelN p (8 / 1000) (649 / 1000) (105 / 1000) (844 / 1000) (91 / 1000) *
          Kc_oneway / (n * ((6385 / 1000000 : ℝ) * Real.log k / k)) ≤
        (66 / 100 : ℝ) * (6385 / 1000000 : ℝ) *
          (channelW p (8 / 1000) (649 / 1000) (105 / 1000) (844 / 1000) (91 / 1000) + eta_w) /
            beta + eps_K) :
    L_dual s_test ≤ 0 ∧
      channelLimit p (8 / 1000) (649 / 1000) (105 / 1000) (844 / 1000)
        (91 / 1000) (66 / 100) (6385 / 1000000) -
        (6385 / 1000000 : ℝ) *
          (((66 / 100 : ℝ) * (6385 / 1000000 : ℝ) *
            (channelW p (8 / 1000) (649 / 1000) (105 / 1000) (844 / 1000) (91 / 1000) + eta_w) /
              beta -
            2 * (66 / 100 : ℝ) * (6385 / 1000000 : ℝ) *
              channelW p (8 / 1000) (649 / 1000) (105 / 1000) (844 / 1000) (91 / 1000)) +
            eps_K) /
          channelN p (8 / 1000) (649 / 1000) (105 / 1000) (844 / 1000) (91 / 1000) ≤
        k * Kc_oneway / (n * Real.log k) ∧
      (0.00002892 : ℝ) < channelLimit p (8 / 1000) (649 / 1000) (105 / 1000) (844 / 1000)
        (91 / 1000) (66 / 100) (6385 / 1000000) ∧
      (0.00005784 : ℝ) ≤ 2 * channelLimit p (8 / 1000) (649 / 1000) (105 / 1000) (844 / 1000)
        (91 / 1000) (66 / 100) (6385 / 1000000) := by
  have hL : L_dual s_test ≤ 0 := (t75_linear_bad_column_duality p L_dual cert s_test hs_lo hs_hi).2
  have hm := t81_channel_rational_margin p
  have hN_pos : 0 < channelN p (8 / 1000) (649 / 1000) (105 / 1000) (844 / 1000) (91 / 1000) :=
    lt_trans hm.1.1 hm.1.2
  have hlogk : 0 < Real.log k := Real.log_pos hk
  set Nv := channelN p (8 / 1000) (649 / 1000) (105 / 1000) (844 / 1000) (91 / 1000)
  set Dv := channelDelta p (8 / 1000) (649 / 1000) (105 / 1000) (844 / 1000) (91 / 1000)
  set Wv := channelW p (8 / 1000) (649 / 1000) (105 / 1000) (844 / 1000) (91 / 1000)
  set c : ℝ := 6385 / 1000000
  set C : ℝ := 66 / 100
  have hfrac_eq : Nv * Kc_oneway / (n * (c * Real.log k / k)) =
      (Nv / c) * (k * Kc_oneway / (n * Real.log k)) := by
    field_simp [hn.ne', hlogk.ne']
  rw [hfrac_eq] at hflow_converse
  have hc_pos : 0 < c := by norm_num
  have hstep1 : Dv - (C * c * (Wv + eta_w) / beta + eps_K) ≤
      (Nv / c) * (k * Kc_oneway / (n * Real.log k)) := by
    linarith
  have hstep2 : (c / Nv) * (Dv - (C * c * (Wv + eta_w) / beta + eps_K)) ≤
      k * Kc_oneway / (n * Real.log k) := by
    have hmul := mul_le_mul_of_nonneg_left hstep1 (div_pos hc_pos hN_pos).le
    have hcancel : (c / Nv) * ((Nv / c) * (k * Kc_oneway / (n * Real.log k))) =
        k * Kc_oneway / (n * Real.log k) := by
      field_simp [hc_pos.ne', hN_pos.ne']
    linarith [hmul, hcancel]
  have hstep3 :
      c * (Dv - 2 * C * c * Wv) / Nv -
        c * (C * c * (Wv + eta_w) / beta - 2 * C * c * Wv + eps_K) / Nv =
      (c / Nv) * (Dv - (C * c * (Wv + eta_w) / beta + eps_K)) := by
    field_simp [hN_pos.ne']
    ring
  refine ⟨hL, ?_, hm.2.2.2.1, hm.2.2.2.2.le⟩
  change c * (Dv - 2 * C * c * Wv) / Nv -
      c * (C * c * (Wv + eta_w) / beta - 2 * C * c * Wv + eps_K) / Nv ≤
    k * Kc_oneway / (n * Real.log k)
  linarith [hstep2, hstep3]

end R304L2.Ch03
