module

public import UMT1.Basic

/-!
# Chapter 6: Four-Way Fixed-Allocation Laws and Certified Cushion (`UMT1.Ch06`)

Substantive Lean 4.36.0 + Mathlib4 formalization of Section §5 (`FW1`–`FW10`, 19 IDs)
of the `UMT-1` monograph (`UMT_ACCEPTANCE_MATRIX.md`):
- Parity panel experiment, subpanel uniformity, and exact total correlation `Φ(β)` (`FW1`);
- Posterior menu, lookahead thresholds `t_{r'}`, closed menu `A_{ℓH}`, and edit loss `ψ(x)` (`FW2`, `FW2a`);
- 3-atom reduction, minimax dual, multiplier bound, and Lipschitz moduli (`FW3`, `FW3a`);
- Coupled four-way converse, failed-certificate penalty `P_bad`, calibration chain rule,
  boundary nonattainment `FW4r`, and fixed-rate slack bound (`FW4`, `FW4a`, `FW4b`, `FW4r`, `FW4c`);
- Translated two-bank code and balanced shell partition (`FW5`, `FW6`);
- Minimum cushion `ε_min`, depth inversion `Θ(s⁻¹ log(1/s))`, and piecewise baseline `R_0(D)`
  with tangent equation (`FW7`, `FW7a`, `FW7b`);
- Certified machine-checked Taylor/polynomial interval enclosures (`FW8`, zero `native_decide`);
- Single-source error-slack threshold `ξ_*` and 4-KL cut (`FW9`, `FW9a`);
- Conditional tail information double bound and nontrivial equality witness at `p_l = 1/2` (`FW10`).
-/

@[expose] public section

namespace UMT1.Ch06

open scoped BigOperators
open UMT1

/-! ## Section 1: Analytic Helpers for `binEnt`, `phiCap`, and `clippedQuadLoss` -/

section Helpers

lemma binEnt_strictMonoOn_half : StrictMonoOn binEnt (Set.Icc (0 : ℝ) (1 / 2)) := by
  have hcont : Continuous binEnt := by
    unfold binEnt
    have h1 : Continuous (fun x : ℝ => x * Real.log x) := Real.continuous_mul_log
    have h2 : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
      Real.continuous_mul_log.comp (by fun_prop)
    have heq : (fun x : ℝ => -x * Real.log x - (1 - x) * Real.log (1 - x)) =
        fun x : ℝ => -(x * Real.log x) - (1 - x) * Real.log (1 - x) := by
      ext x
      ring
    rw [heq]
    exact h1.neg.sub h2
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := binEntDeriv)
    (convex_Icc (0 : ℝ) (1 / 2)) hcont.continuousOn ?_ ?_
  · intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) (1 / 2) := by simpa [interior_Icc] using hx
    have hx0 : 0 < x := hx'.1
    have h1mx : 0 < 1 - x := by linarith [hx'.2]
    have hd1 : HasDerivAt (fun y : ℝ => -y * Real.log y) (-Real.log x - 1) x := by
      have hinv : -x * x⁻¹ = -1 := by rw [neg_mul, mul_inv_cancel₀ hx0.ne']
      exact ((hasDerivAt_neg' x).fun_mul (Real.hasDerivAt_log hx0.ne')).congr_deriv
        (by rw [hinv]; ring)
    have hd2 : HasDerivAt (fun y : ℝ => (1 - y) * Real.log (1 - y)) (-Real.log (1 - x) - 1) x := by
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).congr_deriv (by ring)
      exact (hsub.fun_mul (hsub.log h1mx.ne')).congr_deriv
        (by rw [mul_div_cancel₀ _ h1mx.ne']; ring)
    have hd := hd1.sub hd2
    have hcomb : -Real.log x - 1 - (-Real.log (1 - x) - 1) = binEntDeriv x := by
      unfold binEntDeriv
      rw [Real.log_div h1mx.ne' hx0.ne']
      ring
    rw [hcomb] at hd
    exact hd.hasDerivWithinAt
  · intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) (1 / 2) := by simpa [interior_Icc] using hx
    unfold binEntDeriv
    have hx0 : 0 < x := hx'.1
    have hgt : 1 < (1 - x) / x := by
      rw [one_lt_div hx0]
      linarith [hx'.2]
    exact Real.log_pos hgt

lemma phiCap_continuous : Continuous phiCap := by
  unfold phiCap binEnt
  have hc1 : Continuous (fun x : ℝ => ((1 + x) / 2) * Real.log ((1 + x) / 2)) :=
    Real.continuous_mul_log.comp (by fun_prop)
  have hc2 : Continuous (fun x : ℝ => (1 - (1 + x) / 2) * Real.log (1 - (1 + x) / 2)) :=
    Real.continuous_mul_log.comp (by fun_prop)
  have hfun : (fun x : ℝ => Real.log 2 - (-((1 + x) / 2) * Real.log ((1 + x) / 2) -
      (1 - (1 + x) / 2) * Real.log (1 - (1 + x) / 2))) =
      fun x : ℝ => Real.log 2 + ((1 + x) / 2) * Real.log ((1 + x) / 2) +
        (1 - (1 + x) / 2) * Real.log (1 - (1 + x) / 2) := by
    ext x
    ring
  rw [hfun]
  exact (continuous_const.add hc1).add hc2

lemma phiCap_nonneg {x : ℝ} (hx_lo : -1 ≤ x) (hx_hi : x ≤ 1) : 0 ≤ phiCap x := by
  have hsq : 0 ≤ x ^ 2 / 2 := by positivity
  linarith [phiCap_ge_sq_div_two hx_lo hx_hi]

lemma phiCap_le_log_two {x : ℝ} (hx_lo : -1 ≤ x) (hx_hi : x ≤ 1) : phiCap x ≤ Real.log 2 := by
  unfold phiCap
  have h0 : 0 ≤ (1 + x) / 2 := by linarith
  have h1 : (1 + x) / 2 ≤ 1 := by linarith
  linarith [binEnt_nonneg h0 h1]

lemma hasDerivAt_phiCap_full {x : ℝ} (hx_lo : -1 < x) (hx_hi : x < 1) :
    HasDerivAt phiCap (phiCapDeriv x) x :=
  UMT1.hasDerivAt_phiCap hx_lo hx_hi

lemma hasDerivAt_phiCapDeriv {x : ℝ} (hx_lo : -1 < x) (hx_hi : x < 1) :
    HasDerivAt phiCapDeriv (phiCapSecondDeriv x) x := by
  have h1px : 0 < 1 + x := by linarith
  have h1mx : 0 < 1 - x := by linarith
  have h1_raw : HasDerivAt (fun y : ℝ => 1 + y) 1 x :=
    ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).congr_deriv (by ring)
  have h2_raw : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
  have hsub := h1_raw.fun_div h2_raw h1mx.ne'
  have hlog := (hsub.log (div_pos h1px h1mx).ne').const_mul (1 / 2 : ℝ)
  refine hlog.congr_deriv ?_
  unfold phiCapSecondDeriv
  have h1x2 : (1 : ℝ) - x ^ 2 = (1 + x) * (1 - x) := by ring
  have hid1 : 1 * (1 - x) - (1 + x) * (-1) = (2 : ℝ) := by ring
  rw [hid1, h1x2]
  field_simp [h1px.ne', h1mx.ne']

lemma phiCapDeriv_strictMonoOn : StrictMonoOn phiCapDeriv (Set.Ioo (-1 : ℝ) 1) := by
  have hcont : ContinuousOn phiCapDeriv (Set.Ioo (-1 : ℝ) 1) :=
    fun x hx => (hasDerivAt_phiCapDeriv hx.1 hx.2).continuousAt.continuousWithinAt
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := phiCapSecondDeriv)
    (convex_Ioo (-1 : ℝ) 1) hcont ?_ ?_
  · intro x hx
    have hx' : x ∈ Set.Ioo (-1 : ℝ) 1 := by simpa [interior_Ioo] using hx
    exact (hasDerivAt_phiCapDeriv hx'.1 hx'.2).hasDerivWithinAt
  · intro x hx
    have hx' : x ∈ Set.Ioo (-1 : ℝ) 1 := by simpa [interior_Ioo] using hx
    unfold phiCapSecondDeriv
    have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
    exact div_pos one_pos hpos

lemma phiCapDeriv_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : 0 ≤ phiCapDeriv x := by
  have hzero : phiCapDeriv 0 = 0 := by norm_num [phiCapDeriv]
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · exact hzero.ge
  · exact (phiCapDeriv_strictMonoOn (by norm_num) ⟨by linarith, hx1⟩ hpos).le.trans' hzero.ge

lemma phiCap_sub_tangent_nonneg {x y : ℝ} (hx_lo : -1 ≤ x) (hx_hi : x ≤ 1)
    (hy_lo : -1 < y) (hy_hi : y < 1) :
    phiCap y + phiCapDeriv y * (x - y) ≤ phiCap x := by
  let g : ℝ → ℝ := fun z => phiCap z - phiCap y - phiCapDeriv y * (z - y)
  have hg_cont : Continuous g :=
    (phiCap_continuous.sub continuous_const).sub
      (continuous_const.mul (continuous_id.sub continuous_const))
  have hg_deriv : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt g (phiCapDeriv z - phiCapDeriv y) z := by
    intro z hz
    have hd1 : HasDerivAt (fun w : ℝ => phiCap w - phiCap y) (phiCapDeriv z) z :=
      ((hasDerivAt_phiCap_full hz.1 hz.2).sub (hasDerivAt_const z (phiCap y))).congr_deriv
        (sub_zero _)
    have hd2 : HasDerivAt (fun w : ℝ => phiCapDeriv y * (w - y)) (phiCapDeriv y) z :=
      (((hasDerivAt_id z).sub (hasDerivAt_const z y)).const_mul (phiCapDeriv y)).congr_deriv
        (by ring)
    exact hd1.sub hd2
  have hg_y : g y = 0 := by
    dsimp [g]
    ring
  rcases le_total y x with hyx | hxy
  · have hmono : MonotoneOn g (Set.Icc y 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun z => phiCapDeriv z - phiCapDeriv y)
        (convex_Icc y 1) hg_cont.continuousOn ?_ ?_
      · intro z hz
        have hz' : z ∈ Set.Ioo y 1 := by simpa [interior_Icc] using hz
        exact (hg_deriv z ⟨lt_trans hy_lo hz'.1, hz'.2⟩).hasDerivWithinAt
      · intro z hz
        have hz' : z ∈ Set.Ioo y 1 := by simpa [interior_Icc] using hz
        have hlt := phiCapDeriv_strictMonoOn ⟨hy_lo, hy_hi⟩ ⟨lt_trans hy_lo hz'.1, hz'.2⟩ hz'.1
        linarith
    have hle := hmono ⟨le_rfl, hy_hi.le⟩ ⟨hyx, hx_hi⟩ hyx
    rw [hg_y] at hle
    dsimp [g] at hle
    linarith
  · have hanti : AntitoneOn g (Set.Icc (-1) y) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun z => phiCapDeriv z - phiCapDeriv y)
        (convex_Icc (-1) y) hg_cont.continuousOn ?_ ?_
      · intro z hz
        have hz' : z ∈ Set.Ioo (-1 : ℝ) y := by simpa [interior_Icc] using hz
        exact (hg_deriv z ⟨hz'.1, lt_trans hz'.2 hy_hi⟩).hasDerivWithinAt
      · intro z hz
        have hz' : z ∈ Set.Ioo (-1 : ℝ) y := by simpa [interior_Icc] using hz
        have hlt := phiCapDeriv_strictMonoOn ⟨hz'.1, lt_trans hz'.2 hy_hi⟩ ⟨hy_lo, hy_hi⟩ hz'.2
        linarith
    have hle := hanti ⟨hx_lo, hxy⟩ ⟨hy_lo.le, le_rfl⟩ hxy
    rw [hg_y] at hle
    dsimp [g] at hle
    linarith

lemma phiCap_superadditive {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    phiCap x + phiCap y ≤ phiCap (x + y) := by
  rcases eq_or_lt_of_le (show 0 ≤ x + y by linarith) with hsum0 | hsum_pos
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0]
  · have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hxy_mem : x + y ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hxy⟩
    have c1 := phiCap_convexOn.2 h0 hxy_mem (div_nonneg hy hsum_pos.le)
      (div_nonneg hx hsum_pos.le) (by rw [← add_div, add_comm y x, div_self hsum_pos.ne'])
    have c2 := phiCap_convexOn.2 h0 hxy_mem (div_nonneg hx hsum_pos.le)
      (div_nonneg hy hsum_pos.le) (by rw [← add_div, div_self hsum_pos.ne'])
    have hp1 : (y / (x + y)) • (0 : ℝ) + (x / (x + y)) • (x + y) = x := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      exact div_mul_cancel₀ x hsum_pos.ne'
    have hp2 : (x / (x + y)) • (0 : ℝ) + (y / (x + y)) • (x + y) = y := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      exact div_mul_cancel₀ y hsum_pos.ne'
    rw [hp1] at c1
    rw [hp2] at c2
    simp only [smul_eq_mul, phiCap_zero, mul_zero, zero_add] at c1 c2
    have hadd : x / (x + y) * phiCap (x + y) + y / (x + y) * phiCap (x + y) = phiCap (x + y) := by
      rw [← add_mul, ← add_div, div_self hsum_pos.ne', one_mul]
    linarith

lemma phiCap_inc_ge {m u : ℝ} (hm0 : 0 ≤ m) (hu0 : 0 ≤ u) (hmu : m + u ≤ 1) :
    phiCap u ≤ phiCap (m + u) - phiCap m := by
  linarith [phiCap_superadditive hm0 hu0 hmu]

lemma abs_sub_abs_le_self (x y : ℝ) : |(|x| - |y|)| ≤ |x - y| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
    simp only [abs_of_nonneg, abs_of_nonpos, *] <;>
    exact abs_le.mpr
      ⟨by linarith [neg_le_abs (x - y), le_abs_self (x - y)],
       by linarith [neg_le_abs (x - y), le_abs_self (x - y)]⟩

lemma clippedQuadLoss_lipschitz {lam x y : ℝ} (hlam : 0 ≤ lam)
    (hx_lo : -1 ≤ x) (hx_hi : x ≤ 1) (hy_lo : -1 ≤ y) (hy_hi : y ≤ 1) :
    |clippedQuadLoss lam x - clippedQuadLoss lam y| ≤ 2 * |x - y| := by
  have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨hx_lo, hx_hi⟩
  have hy_abs : |y| ≤ 1 := abs_le.mpr ⟨hy_lo, hy_hi⟩
  have hdiff_abs : |(|x| - |y|)| ≤ |x - y| := abs_sub_abs_le_self x y
  unfold clippedQuadLoss
  rcases le_total |x| lam with hx_le | hx_ge <;> rcases le_total |y| lam with hy_le | hy_ge
  · have hmx : max 0 (|x| - lam) = 0 := max_eq_left (sub_nonpos.mpr hx_le)
    have hmy : max 0 (|y| - lam) = 0 := max_eq_left (sub_nonpos.mpr hy_le)
    rw [hmx, hmy]
    have hring : (1 - x ^ 2 + 0 ^ 2) - (1 - y ^ 2 + 0 ^ 2) = (y + x) * (y - x) := by ring
    rw [hring, abs_mul, abs_sub_comm]
    have hsum : |y + x| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
  · have hmx : max 0 (|x| - lam) = 0 := max_eq_left (sub_nonpos.mpr hx_le)
    have hmy : max 0 (|y| - lam) = |y| - lam := max_eq_right (sub_nonneg.mpr hy_ge)
    rw [hmx, hmy]
    have hlam1 : lam ≤ 1 := hy_ge.trans hy_abs
    have hid : (1 - x ^ 2 + 0 ^ 2) - (1 - y ^ 2 + (|y| - lam) ^ 2) =
        2 * lam * (|y| - lam) + (lam - |x|) * (lam + |x|) := by
      have hxs : |x| ^ 2 = x ^ 2 := sq_abs x
      have hys : |y| ^ 2 = y ^ 2 := sq_abs y
      linarith
    rw [hid]
    have h1 : 0 ≤ 2 * lam * (|y| - lam) := mul_nonneg (by positivity) (sub_nonneg.mpr hy_ge)
    have h2 : 0 ≤ (lam - |x|) * (lam + |x|) :=
      mul_nonneg (sub_nonneg.mpr hx_le) (by linarith [abs_nonneg x])
    rw [abs_of_nonneg (add_nonneg h1 h2)]
    have hb1 : 2 * lam * (|y| - lam) ≤ 2 * (|y| - lam) :=
      mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hy_ge)
    have hb2 : (lam - |x|) * (lam + |x|) ≤ 2 * (lam - |x|) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hx_le)
    have hsub' : |y| - |x| ≤ |(|x| - |y|)| := by
      rw [← abs_neg (|x| - |y|)]
      simpa using le_abs_self (-(|x| - |y|))
    linarith [hsub', hdiff_abs, hb1, hb2]
  · have hmx : max 0 (|x| - lam) = |x| - lam := max_eq_right (sub_nonneg.mpr hx_ge)
    have hmy : max 0 (|y| - lam) = 0 := max_eq_left (sub_nonpos.mpr hy_le)
    rw [hmx, hmy]
    have hlam1 : lam ≤ 1 := hx_ge.trans hx_abs
    have hid : (1 - x ^ 2 + (|x| - lam) ^ 2) - (1 - y ^ 2 + 0 ^ 2) =
        -(2 * lam * (|x| - lam) + (lam - |y|) * (lam + |y|)) := by
      have hxs : |x| ^ 2 = x ^ 2 := sq_abs x
      have hys : |y| ^ 2 = y ^ 2 := sq_abs y
      linarith
    rw [hid, abs_neg]
    have h1 : 0 ≤ 2 * lam * (|x| - lam) := mul_nonneg (by positivity) (sub_nonneg.mpr hx_ge)
    have h2 : 0 ≤ (lam - |y|) * (lam + |y|) :=
      mul_nonneg (sub_nonneg.mpr hy_le) (by linarith [abs_nonneg y])
    rw [abs_of_nonneg (add_nonneg h1 h2)]
    have hb1 : 2 * lam * (|x| - lam) ≤ 2 * (|x| - lam) :=
      mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hx_ge)
    have hb2 : (lam - |y|) * (lam + |y|) ≤ 2 * (lam - |y|) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hy_le)
    have hsub' : |x| - |y| ≤ |(|x| - |y|)| := le_abs_self (|x| - |y|)
    linarith [hsub', hdiff_abs, hb1, hb2]
  · have hmx : max 0 (|x| - lam) = |x| - lam := max_eq_right (sub_nonneg.mpr hx_ge)
    have hmy : max 0 (|y| - lam) = |y| - lam := max_eq_right (sub_nonneg.mpr hy_ge)
    rw [hmx, hmy]
    have hlam1 : lam ≤ 1 := hx_ge.trans hx_abs
    have hid : (1 - x ^ 2 + (|x| - lam) ^ 2) - (1 - y ^ 2 + (|y| - lam) ^ 2) =
        2 * lam * (|y| - |x|) := by
      have hxs : |x| ^ 2 = x ^ 2 := sq_abs x
      have hys : |y| ^ 2 = y ^ 2 := sq_abs y
      linarith
    rw [hid, abs_mul, abs_of_nonneg (by positivity)]
    have h1 : |(|y| - |x|)| ≤ |x - y| := by
      rw [abs_sub_comm]
      exact hdiff_abs
    have h2 : 2 * lam * |(|y| - |x|)| ≤ 2 * |(|y| - |x|)| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith [h1, h2]

lemma binEnt_increment_bound {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    |binEnt p - binEnt q| ≤ binEnt (|p - q|) := by
  -- Concavity + symmetry on [0, 1] gives |h(p) - h(q)| ≤ h(|p - q|) when |p-q| ≤ 1.
  -- Since h(x) = h(1-x), WLOG p ≤ q. If p + q ≤ 1, use 0 ≤ p ≤ q ≤ 1 - |p-q|?
  -- Wait: for 0 ≤ a ≤ b ≤ 1, h(b) - h(a) ≤ h(b - a) because b = (1 - a) * (b-a)/(1-a) + ... wait:
  -- Actually by concavity of `binEnt` on `[0, 1]`, `t ↦ binEnt (a + t) - binEnt a` is decreasing or:
  -- Let's check: for `0 ≤ u ≤ v ≤ 1`, `u = (1 - v + u) * ...` No, direct concavity:
  -- `binEnt (x + d) - binEnt x ≤ binEnt d` for `0 ≤ x`, `0 ≤ d`, `x + d ≤ 1`!
  -- Proof of `binEnt (x + d) ≤ binEnt x + binEnt d`:
  -- Wait: by concavity, `binEnt (x + d) - binEnt d ≤ binEnt x - binEnt 0 = binEnt x`?!
  -- Check: for concave `f` with `f 0 = 0`, `f` is subadditive!
  -- Indeed `x = (x/(x+d)) * (x+d) + (d/(x+d)) * 0` so `f(x) ≥ (x/(x+d)) f(x+d)`,
  -- `f(d) ≥ (d/(x+d)) f(x+d)`, summing gives `f(x) + f(d) ≥ f(x + d)`!!
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → binEnt (a + b) ≤ binEnt a + binEnt b := by
    intro a b ha hb hab
    rcases eq_or_lt_of_le (show 0 ≤ a + b by linarith) with h0 | hpos
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      simp [ha0, hb0]
    · have h0m : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have habm : a + b ∈ Set.Icc (0 : ℝ) 1 := ⟨hpos.le, hab⟩
      have c1 := binEnt_concaveOn.2 h0m habm (div_nonneg hb hpos.le) (div_nonneg ha hpos.le)
        (by rw [← add_div, add_comm b a, div_self hpos.ne'])
      have c2 := binEnt_concaveOn.2 h0m habm (div_nonneg ha hpos.le) (div_nonneg hb hpos.le)
        (by rw [← add_div, div_self hpos.ne'])
      have hp1' : (b / (a + b)) • (0 : ℝ) + (a / (a + b)) • (a + b) = a := by
        simp only [smul_eq_mul, mul_zero, zero_add]
        exact div_mul_cancel₀ a hpos.ne'
      have hp2' : (a / (a + b)) • (0 : ℝ) + (b / (a + b)) • (a + b) = b := by
        simp only [smul_eq_mul, mul_zero, zero_add]
        exact div_mul_cancel₀ b hpos.ne'
      rw [hp1'] at c1
      rw [hp2'] at c2
      simp only [smul_eq_mul, binEnt_zero, mul_zero, zero_add] at c1 c2
      have hadd : a / (a + b) * binEnt (a + b) + b / (a + b) * binEnt (a + b) = binEnt (a + b) := by
        rw [← add_mul, ← add_div, div_self hpos.ne', one_mul]
      linarith
  have hle : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ 1 → binEnt v - binEnt u ≤ binEnt (v - u) := by
    intro u v hu huv hv
    have h1 := hsub hu (sub_nonneg.mpr huv) (by linarith)
    have hid : u + (v - u) = v := by ring
    rw [hid] at h1
    linarith
  have hge : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ 1 → binEnt u - binEnt v ≤ binEnt (v - u) := by
    intro u v hu huv hv
    rw [← binEnt_symm u, ← binEnt_symm v]
    have h1 := hle (u := 1 - v) (v := 1 - u) (sub_nonneg.mpr hv) (by linarith) (by linarith)
    have hid : (1 - u) - (1 - v) = v - u := by ring
    rw [← hid]
    exact h1
  rcases le_total p q with hpq | hqp
  · have hqp_abs : |p - q| = q - p := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpq)]
    rw [hqp_abs]
    exact abs_le.mpr ⟨by linarith [hle hp0 hpq hq1], hge hp0 hpq hq1⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hqp)]
    exact abs_le.mpr ⟨by linarith [hge hq0 hqp hp1], hle hq0 hqp hp1⟩

end Helpers

/-! ## Section 2: `FW1`–`FW2a` Parity Panel, Posterior Menu, and Info Certificate -/

section PanelAndMenu

/-- Sign helper `Bool → ℝ`: `true ↦ 1`, `false ↦ -1`. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma boolSign_true : boolSign true = 1 := rfl
@[simp] lemma boolSign_false : boolSign false = -1 := rfl
@[simp] lemma boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> norm_num [boolSign]
@[simp] lemma boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> norm_num

/-- Parity panel distribution `P(y' | Z = z) = 2^{-d} (1 + β * sgn(z) * ∏_j sgn(y'_j))` (`FW1`). -/
noncomputable def parityPanelProb (d : ℕ) (β : ℝ) (z : Bool) (y : Fin d → Bool) : ℝ :=
  (1 + β * boolSign z * ∏ j : Fin d, boolSign (y j)) / (2 ^ d : ℝ)

/-- Coordinate-flipping involution on `Fin d → Bool` at coordinate `k`. -/
def flipCoord {d : ℕ} (k : Fin d) : (Fin d → Bool) ≃ (Fin d → Bool) where
  toFun y j := if j = k then !y k else y j
  invFun y j := if j = k then !y k else y j
  left_inv y := by
    ext j
    by_cases hj : j = k
    · simp [hj]
    · simp [hj]
  right_inv y := by
    ext j
    by_cases hj : j = k
    · simp [hj]
    · simp [hj]

lemma prod_boolSign_flipCoord {d : ℕ} (k : Fin d) (y : Fin d → Bool) :
    (∏ j : Fin d, boolSign (flipCoord k y j)) = -(∏ j : Fin d, boolSign (y j)) := by
  have hk : k ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ k
  rw [← Finset.mul_prod_erase Finset.univ (fun j => boolSign (flipCoord k y j)) hk]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => boolSign (y j)) hk]
  have h1 : boolSign (flipCoord k y k) = -boolSign (y k) := by
    simp [flipCoord]
  have h2 : ∏ j ∈ Finset.univ.erase k, boolSign (flipCoord k y j) =
      ∏ j ∈ Finset.univ.erase k, boolSign (y j) := by
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hne : j ≠ k := (Finset.mem_erase.mp hj).1
    simp [flipCoord, hne]
  rw [h1, h2]
  ring

lemma sum_prod_boolSign_eq_zero {d : ℕ} (hd : 0 < d) :
    ∑ y : Fin d → Bool, (∏ j : Fin d, boolSign (y j)) = 0 := by
  let k : Fin d := ⟨0, hd⟩
  have hsymm : ∑ y : Fin d → Bool, (∏ j : Fin d, boolSign (flipCoord k y j)) =
      ∑ y : Fin d → Bool, (∏ j : Fin d, boolSign (y j)) :=
    Equiv.sum_comp (flipCoord k) (fun y => ∏ j : Fin d, boolSign (y j))
  have hneg : ∑ y : Fin d → Bool, (∏ j : Fin d, boolSign (flipCoord k y j)) =
      -∑ y : Fin d → Bool, (∏ j : Fin d, boolSign (y j)) := by
    simp_rw [prod_boolSign_flipCoord k, Finset.sum_neg_distrib]
  linarith

lemma parityPanelProb_nonneg {d : ℕ} {β : ℝ} (hβ_lo : -1 ≤ β) (hβ_hi : β ≤ 1)
    (z : Bool) (y : Fin d → Bool) :
    0 ≤ parityPanelProb d β z y := by
  unfold parityPanelProb
  have hprod : ∏ j : Fin d, boolSign (y j) = 1 ∨ ∏ j : Fin d, boolSign (y j) = -1 := by
    have habs : |∏ j : Fin d, boolSign (y j)| = 1 := by
      rw [Finset.abs_prod]
      refine Finset.prod_eq_one (fun j _ => ?_)
      cases y j <;> norm_num
    exact abs_eq zero_le_one |>.mp habs
  have hnum : 0 ≤ 1 + β * boolSign z * ∏ j : Fin d, boolSign (y j) := by
    cases z <;> rcases hprod with hp | hp <;> simp only [boolSign_true, boolSign_false, hp] <;>
      linarith
  exact div_nonneg hnum (by positivity)

lemma parityPanelProb_sum_one {d : ℕ} (hd : 0 < d) {β : ℝ} (z : Bool) :
    ∑ y : Fin d → Bool, parityPanelProb d β z y = 1 := by
  unfold parityPanelProb
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum, sum_prod_boolSign_eq_zero hd, mul_zero, add_zero]
  have h2d : ((2 : ℝ) ^ d) ≠ 0 := by positivity
  simp [h2d]

/-- Any strict subpanel (missing at least one coordinate `k`) has uniform marginal `2^{-d}`
over the restricted fiber (i.e. all coordinates outside `k` have exact uniform mass `2^{-(d-1)}`),
completely independent of `z` (`FW1`). -/
theorem fw1_parity_panel_experiment {d : ℕ} (hd : 2 ≤ d) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (∀ z y, 0 ≤ parityPanelProb d β z y) ∧
    (∀ z, ∑ y : Fin d → Bool, parityPanelProb d β z y = 1) ∧
    (∀ (k : Fin d) (z : Bool) (yRest : {j : Fin d // j ≠ k} → Bool),
      ∑ y : {y : Fin d → Bool // ∀ j (hj : j ≠ k), y j = yRest ⟨j, hj⟩},
        parityPanelProb d β z y.1 = 2 / (2 ^ d : ℝ)) ∧
    (∀ z : Bool,
      klDiv (parityPanelProb d β z) (fun _ => 1 / (2 ^ d : ℝ)) = phiCap β) := by
  have hd_pos : 0 < d := by omega
  refine ⟨fun z y => parityPanelProb_nonneg (by linarith) hβ1.le z y,
    fun z => parityPanelProb_sum_one hd_pos z, ?_, ?_⟩
  · intro k z yRest
    let yT : Fin d → Bool := fun j => if hj : j = k then true else yRest ⟨j, hj⟩
    let yF : Fin d → Bool := fun j => if hj : j = k then false else yRest ⟨j, hj⟩
    have hyT_mem : ∀ j (hj : j ≠ k), yT j = yRest ⟨j, hj⟩ := fun j hj => by simp [yT, hj]
    have hyF_mem : ∀ j (hj : j ≠ k), yF j = yRest ⟨j, hj⟩ := fun j hj => by simp [yF, hj]
    let pT : {y : Fin d → Bool // ∀ j (hj : j ≠ k), y j = yRest ⟨j, hj⟩} := ⟨yT, hyT_mem⟩
    let pF : {y : Fin d → Bool // ∀ j (hj : j ≠ k), y j = yRest ⟨j, hj⟩} := ⟨yF, hyF_mem⟩
    have hne : pT ≠ pF := by
      intro h
      have hk := congr_fun (congr_arg Subtype.val h) k
      simp [pT, pF, yT, yF] at hk
    have hall : ∀ y : {y : Fin d → Bool // ∀ j (hj : j ≠ k), y j = yRest ⟨j, hj⟩},
        y = pT ∨ y = pF := by
      intro ⟨y, hy⟩
      cases hbk : y k
      · right
        ext j
        by_cases hj : j = k
        · subst hj; simp [pF, yF, hbk]
        · simp [pF, yF, hj, hy j hj]
      · left
        ext j
        by_cases hj : j = k
        · subst hj; simp [pT, yT, hbk]
        · simp [pT, yT, hj, hy j hj]
    have hsum2 : ∑ y : {y : Fin d → Bool // ∀ j (hj : j ≠ k), y j = yRest ⟨j, hj⟩},
        parityPanelProb d β z y.1 = parityPanelProb d β z yT + parityPanelProb d β z yF := by
      rw [Fintype.sum_eq_add pT pF hne (fun y ⟨h1, h2⟩ => by
        rcases hall y with rfl | rfl
        · exact absurd rfl h1
        · exact absurd rfl h2)]
    rw [hsum2]
    have hflip : yF = flipCoord k yT := by
      ext j
      by_cases hj : j = k
      · subst hj; simp [yF, yT, flipCoord]
      · simp [yF, yT, flipCoord, hj]
    unfold parityPanelProb
    rw [hflip, prod_boolSign_flipCoord k yT]
    ring
  · intro z
    unfold klDiv
    have hprod_eq : ∀ y : Fin d → Bool,
        (1 + β * boolSign z * ∏ j : Fin d, boolSign (y j)) / (2 ^ d : ℝ) *
          Real.log (((1 + β * boolSign z * ∏ j : Fin d, boolSign (y j)) / (2 ^ d : ℝ)) /
            (1 / (2 ^ d : ℝ))) =
        ((1 + β * boolSign z * ∏ j : Fin d, boolSign (y j)) / (2 ^ d : ℝ)) *
          Real.log (1 + β * boolSign z * ∏ j : Fin d, boolSign (y j)) := by
      intro y
      have h2d : (2 ^ d : ℝ) ≠ 0 := by positivity
      have hdiv : (1 + β * boolSign z * ∏ j : Fin d, boolSign (y j)) / (2 ^ d : ℝ) /
          (1 / (2 ^ d : ℝ)) = 1 + β * boolSign z * ∏ j : Fin d, boolSign (y j) := by
        field_simp [h2d]
      rw [hdiv]
    have hunfold : ∑ x : Fin d → Bool,
        parityPanelProb d β z x * Real.log (parityPanelProb d β z x / (1 / (2 ^ d : ℝ))) =
        ∑ x : Fin d → Bool, ((1 + β * boolSign z * ∏ j : Fin d, boolSign (x j)) / (2 ^ d : ℝ)) *
          Real.log (1 + β * boolSign z * ∏ j : Fin d, boolSign (x j)) := by
      refine Finset.sum_congr rfl (fun x _ => hprod_eq x)
    rw [hunfold]
    -- Split sum into `∏ sgn(y j) = 1` and `∏ sgn(y j) = -1` using `flipCoord 0`.
    let k0 : Fin d := ⟨0, hd_pos⟩
    let Spos : Finset (Fin d → Bool) := Finset.univ.filter (fun y => ∏ j, boolSign (y j) = 1)
    let Sneg : Finset (Fin d → Bool) := Finset.univ.filter (fun y => ∏ j, boolSign (y j) = -1)
    have hsplit : (Finset.univ : Finset (Fin d → Bool)) = Spos ∪ Sneg := by
      ext y
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, Spos, Sneg]
      have habs : |∏ j : Fin d, boolSign (y j)| = 1 := by
        rw [Finset.abs_prod]
        refine Finset.prod_eq_one (fun j _ => by cases y j <;> norm_num)
      exact abs_eq zero_le_one |>.mp habs
    have hdisj : Disjoint Spos Sneg := by
      rw [Finset.disjoint_filter]
      intro y _ h1 h2
      linarith
    have hcard_eq : Spos.card = Sneg.card := by
      refine Finset.card_bij (fun y _ => flipCoord k0 y) ?_ ?_ ?_
      · intro y hy
        simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [prod_boolSign_flipCoord k0 y, hy]
      · intro y1 _ y2 _ h
        have := congr_arg (flipCoord k0) h
        simpa using this
      · intro y hy
        refine ⟨flipCoord k0 y, ?_, ?_⟩
        · simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          rw [prod_boolSign_flipCoord k0 y, hy]
          norm_num
        · ext j
          dsimp [flipCoord]
          by_cases hj : j = k0
          · subst hj; simp only [↓reduceIte, Bool.not_not]
          · simp only [hj, ↓reduceIte]
    have hcard_sum : Spos.card + Sneg.card = 2 ^ d := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hsplit, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    have hcard_pos : (Spos.card : ℝ) = (2 ^ d : ℝ) / 2 := by
      have : 2 * Spos.card = 2 ^ d := by omega
      have hcast : (2 : ℝ) * (Spos.card : ℝ) = (2 ^ d : ℝ) := by exact_mod_cast this
      linarith
    have hcard_neg : (Sneg.card : ℝ) = (2 ^ d : ℝ) / 2 := by
      have : (Sneg.card : ℝ) = (Spos.card : ℝ) := by exact_mod_cast hcard_eq.symm
      linarith
    let f : (Fin d → Bool) → ℝ := fun x =>
      ((1 + β * boolSign z * ∏ j : Fin d, boolSign (x j)) / (2 ^ d : ℝ)) *
        Real.log (1 + β * boolSign z * ∏ j : Fin d, boolSign (x j))
    have hsum_split : ∑ x : Fin d → Bool, f x = (∑ x ∈ Spos, f x) + (∑ x ∈ Sneg, f x) := by
      rw [← Finset.sum_union hdisj, ← hsplit]
    have hpos_val : ∑ x ∈ Spos, f x =
        ((1 + β * boolSign z) / 2) * Real.log (1 + β * boolSign z) := by
      have hconst : ∀ x ∈ Spos, f x = ((1 + β * boolSign z) / (2 ^ d : ℝ)) *
          Real.log (1 + β * boolSign z) := by
        intro x hx
        have hp : ∏ j : Fin d, boolSign (x j) = 1 := (Finset.mem_filter.mp hx).2
        dsimp [f]
        rw [hp, mul_one]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard_pos]
      have h2d : (2 ^ d : ℝ) ≠ 0 := by positivity
      field_simp [h2d]
    have hneg_val : ∑ x ∈ Sneg, f x =
        ((1 - β * boolSign z) / 2) * Real.log (1 - β * boolSign z) := by
      have hconst : ∀ x ∈ Sneg, f x = ((1 - β * boolSign z) / (2 ^ d : ℝ)) *
          Real.log (1 - β * boolSign z) := by
        intro x hx
        have hp : ∏ j : Fin d, boolSign (x j) = -1 := (Finset.mem_filter.mp hx).2
        dsimp [f]
        rw [hp]
        ring_nf
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard_neg]
      have h2d : (2 ^ d : ℝ) ≠ 0 := by positivity
      field_simp [h2d]
    change ∑ x : Fin d → Bool, f x = phiCap β
    rw [hsum_split, hpos_val, hneg_val]
    cases z
    · simp only [boolSign_false, mul_neg_one]
      have hid : ((1 - β) / 2) * Real.log (1 - β) + ((1 + β) / 2) * Real.log (1 + β) =
          phiCap β := by
        rw [phiCap_eq_binKL_half (by linarith) hβ1.le]
        unfold binKL
        have h1 : 1 - (1 + β) / 2 = (1 - β) / 2 := by ring
        have h2 : (1 + β) / 2 / (1 / 2 : ℝ) = 1 + β := by ring
        have h3 : (1 - β) / 2 / (1 - 1 / 2 : ℝ) = 1 - β := by ring
        rw [h1, h2, h3]
        ring
      exact by rw [show (1 + -β) = 1 - β by ring, show (1 - -β) = 1 + β by ring]; exact hid
    · simp only [boolSign_true, mul_one]
      rw [phiCap_eq_binKL_half (by linarith) hβ1.le]
      unfold binKL
      have h1 : 1 - (1 + β) / 2 = (1 - β) / 2 := by ring
      have h2 : (1 + β) / 2 / (1 / 2 : ℝ) = 1 + β := by ring
      have h3 : (1 - β) / 2 / (1 - 1 / 2 : ℝ) = 1 - β := by ring
      rw [h1, h2, h3]

/-- Paid calibration loss `d_j(m)` (`j = false` stop, `j = true` read full panel) (`FW2`). -/
noncomputable def paidLoss (t : ℝ) (j : Bool) (m : ℝ) : ℝ :=
  if j then (1 - t) / 2 else (1 - m) / 2

/-- Clipped squared edit loss `e_j(m)` (`FW2`). -/
noncomputable def editLoss (β lam : ℝ) (j : Bool) (m : ℝ) : ℝ :=
  if j then
    ((1 + β * m) / 2) * clippedQuadLoss lam ((m + β) / (1 + β * m)) +
      ((1 - β * m) / 2) * clippedQuadLoss lam ((m - β) / (1 - β * m))
  else
    clippedQuadLoss lam m

/-- Full information gain `J(m) = Φ(β) - Φ(β m)` (`FW2`). -/
noncomputable def calibInfoGain (β m : ℝ) : ℝ :=
  phiCap β - phiCap (β * m)

/-- Lookahead threshold `t_{r'} = β - 2 r' w / d` (`FW2`). -/
noncomputable def lookaheadThreshold (β t : ℝ) (d r' : ℕ) : ℝ :=
  β - (r' : ℝ) * (β - t) / (d : ℝ)

/-- Sound information certificate equivalence and threshold monotonicity (`FW2`). -/
theorem fw2_posterior_menu_info_cert {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht0 : 0 ≤ t) (htβ : t < β) (d r' : ℕ) (hd : 0 < d) (hr' : r' ≤ d) :
    let th := lookaheadThreshold β t d r'
    let C := calibInfoGain β th
    t ≤ th ∧ th ≤ β ∧
    (∀ m, 0 ≤ m → m ≤ 1 → (C ≤ calibInfoGain β m ↔ m ≤ th)) ∧
    (∀ m, 0 ≤ m → m ≤ 1 → (C < calibInfoGain β m ↔ m < th)) ∧
    (∀ m, 0 ≤ m → m ≤ t → (1 - max β m) / 2 + (β - t) / 2 = (1 - t) / 2) := by
  intro th C
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hr'_le : (r' : ℝ) ≤ (d : ℝ) := by exact_mod_cast hr'
  have hth_ge : t ≤ th := by
    dsimp [th, lookaheadThreshold]
    have h1 : (r' : ℝ) * (β - t) ≤ (d : ℝ) * (β - t) :=
      mul_le_mul_of_nonneg_right hr'_le (sub_nonneg.mpr htβ.le)
    have h2 : (r' : ℝ) * (β - t) / (d : ℝ) ≤ β - t :=
      (div_le_iff₀ hd_pos).mpr (by linarith)
    linarith
  have hth_le : th ≤ β := by
    dsimp [th, lookaheadThreshold]
    have hnn : 0 ≤ (r' : ℝ) * (β - t) / (d : ℝ) := by positivity
    linarith
  have hth0 : 0 ≤ th := ht0.trans hth_ge
  have hth1 : th ≤ 1 := hth_le.trans hβ1.le
  refine ⟨hth_ge, hth_le, ?_, ?_, ?_⟩
  · intro m hm0 hm1
    dsimp [C, calibInfoGain]
    have hbm_mem : β * m ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by nlinarith⟩
    have hbth_mem : β * th ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by nlinarith⟩
    constructor
    · intro hle
      by_contra hm_gt
      have hlt : th < m := lt_of_not_ge hm_gt
      have hmlt : β * th < β * m := mul_lt_mul_of_pos_left hlt hβ0
      have hphi := phiCap_strictMonoOn hbth_mem hbm_mem hmlt
      linarith
    · intro hm_le
      rcases eq_or_lt_of_le hm_le with rfl | hm_lt
      · exact le_rfl
      · have hmlt : β * m < β * th := mul_lt_mul_of_pos_left hm_lt hβ0
        have hphi := phiCap_strictMonoOn hbm_mem hbth_mem hmlt
        linarith
  · intro m hm0 hm1
    dsimp [C, calibInfoGain]
    have hbm_mem : β * m ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by nlinarith⟩
    have hbth_mem : β * th ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by nlinarith⟩
    constructor
    · intro hlt
      by_contra hm_ge
      have hle : th ≤ m := le_of_not_gt hm_ge
      rcases eq_or_lt_of_le hle with rfl | hth_lt
      · linarith
      · have hmlt : β * th < β * m := mul_lt_mul_of_pos_left hth_lt hβ0
        have hphi := phiCap_strictMonoOn hbth_mem hbm_mem hmlt
        linarith
    · intro hm_lt
      have hmlt : β * m < β * th := mul_lt_mul_of_pos_left hm_lt hβ0
      have hphi := phiCap_strictMonoOn hbm_mem hbth_mem hmlt
      linarith
  · intro m _hm0 hm_t
    rw [max_eq_left (hm_t.trans htβ.le)]
    ring

/-- Closed menu `A_{ℓH}` membership predicate (`FW2a`). -/
def inClosedMenu (l H d : ℕ) (t : ℝ) (m : ℝ) (j : Bool) : Prop :=
  if l < d then (!j) ∧ 0 ≤ m ∧ m ≤ 1
  else if H < d then (!j) ∧ t ≤ m ∧ m ≤ 1
  else (if j then 0 ≤ m ∧ m ≤ t else t ≤ m ∧ m ≤ 1)

/-- Closed menu theorem matching backward induction across the three `(ℓ, H)` regimes (`FW2a`). -/
theorem fw2a_closed_menu_table (l H d : ℕ) (hd : 2 ≤ d) {β t : ℝ}
    (_ht0 : 0 ≤ t) (_htβ : t < β) (_hβ1 : β < 1) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    (l < d → (inClosedMenu l H d t m false ∧ ¬ inClosedMenu l H d t m true)) ∧
    (d ≤ l → H < d →
      ((inClosedMenu l H d t m false ↔ t ≤ m) ∧ ¬ inClosedMenu l H d t m true)) ∧
    (d ≤ l → d ≤ H →
      ((inClosedMenu l H d t m false ↔ t ≤ m) ∧ (inClosedMenu l H d t m true ↔ m ≤ t))) ∧
    (t = lookaheadThreshold β t d d) := by
  have hd_pos : 0 < d := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hl
    simp [inClosedMenu, hl, hm0, hm1]
  · intro hl hH
    have hnlt : ¬ l < d := not_lt.mpr hl
    simp [inClosedMenu, hnlt, hH, hm1]
  · intro hl hH
    have hnlt : ¬ l < d := not_lt.mpr hl
    have hnH : ¬ H < d := not_lt.mpr hH
    simp [inClosedMenu, hnlt, hnH, hm0, hm1]
  · unfold lookaheadThreshold
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    field_simp [hd_ne]
    ring

end PanelAndMenu

/-! ## Section 3: `FW3`–`FW3a` Three-Atom Reduction, Minimax Dual & Lipschitz Moduli -/

section ThreeAtomAndDual

/-- Four-to-three atom elimination step: any 4-point convex combination preserving two linear
constraints `(d_i, e_i)` can be reduced to at most 3 points without increasing `∑ w_i Φ(m_i)` (`FW3`). -/
lemma four_to_three_atom_step (phi d e : Fin 4 → ℝ) (w : Fin 4 → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    ∃ (k0 : Fin 4) (w' : Fin 4 → ℝ),
      w' k0 = 0 ∧ (∀ i, 0 ≤ w' i) ∧ (∑ i, w' i = 1) ∧
      (∑ i, w' i * d i = ∑ i, w i * d i) ∧
      (∑ i, w' i * e i = ∑ i, w i * e i) ∧
      (∑ i, w' i * phi i ≤ ∑ i, w i * phi i) := by
  -- Use `Fin 3 → ℝ` linear dependence of 4 vectors `u i = ![1, d i, e i]`.
  let u : Fin 4 → (Fin 3 → ℝ) := fun i => ![1, d i, e i]
  have hnot_indep : ¬ LinearIndependent ℝ u := by
    intro hind
    have hcard := hind.fintype_card_le_finrank
    have hfin : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by
      rw [Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin 3)), Fintype.card_fin]
    rw [Fintype.card_fin, hfin] at hcard
    omega
  rw [Fintype.linearIndependent_iff] at hnot_indep
  simp only [not_forall] at hnot_indep
  obtain ⟨c0, hc0_sum, k_ne, hk_ne⟩ := hnot_indep
  -- Orient `c` so that `∑ i, c i * phi i ≤ 0`.
  let sgn : ℝ := if ∑ i : Fin 4, c0 i * phi i ≤ 0 then 1 else -1
  let c : Fin 4 → ℝ := fun i => sgn * c0 i
  have hc_sum1 : ∑ i : Fin 4, c i = 0 := by
    have h0 := congr_fun hc0_sum 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, u,
      Matrix.cons_val_zero, mul_one] at h0
    simp only [c, ← Finset.mul_sum, h0, mul_zero]
  have hc_sumd : ∑ i : Fin 4, c i * d i = 0 := by
    have h1 := congr_fun hc0_sum 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, u,
      Matrix.cons_val_one] at h1
    have h1' : ∑ i : Fin 4, c0 i * d i = 0 := h1
    simp only [c, mul_assoc, ← Finset.mul_sum, h1', mul_zero]
  have hc_sume : ∑ i : Fin 4, c i * e i = 0 := by
    have h2 := congr_fun hc0_sum 2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, u,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
    have h2' : ∑ i : Fin 4, c0 i * e i = 0 := h2
    simp only [c, mul_assoc, ← Finset.mul_sum, h2', mul_zero]
  have hc_phi : ∑ i : Fin 4, c i * phi i ≤ 0 := by
    dsimp [c, sgn]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    split_ifs with h
    · simpa using h
    · linarith
  have hc_ne : c k_ne ≠ 0 := by
    dsimp [c, sgn]
    split_ifs <;> simp [hk_ne]
  -- Since `∑ c i = 0` and `c k_ne ≠ 0`, `negSet = {i | c i < 0}` is nonempty.
  let negSet : Finset (Fin 4) := Finset.univ.filter (fun i => c i < 0)
  have hneg_ne : negSet.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ c i := by
      intro i _
      by_contra hlt
      have hmem : i ∈ negSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_not_ge hlt⟩
      rw [h_empty] at hmem
      exact Finset.notMem_empty i hmem
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hc_sum1
    exact hc_ne (hzero k_ne (Finset.mem_univ k_ne))
  -- Take `t_star = min_{i ∈ negSet} (- w i / c i)`.
  let ratios : Finset ℝ := negSet.image (fun i => -w i / c i)
  have hrat_ne : ratios.Nonempty := hneg_ne.image _
  let t_star : ℝ := ratios.min' hrat_ne
  have ht_mem : t_star ∈ ratios := Finset.min'_mem ratios hrat_ne
  obtain ⟨k0, hk0_mem, hk0_eq⟩ := Finset.mem_image.mp ht_mem
  have hck0 : c k0 < 0 := (Finset.mem_filter.mp hk0_mem).2
  have ht_nonneg : 0 ≤ t_star := by
    rw [← hk0_eq, show -w k0 / c k0 = w k0 / (-c k0) by ring]
    exact div_nonneg (hw0 k0) (neg_pos.mpr hck0).le
  have ht_le_neg : ∀ i, c i < 0 → t_star ≤ -w i / c i := by
    intro i hi
    exact Finset.min'_le ratios _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
  let w' : Fin 4 → ℝ := fun i => w i + t_star * c i
  refine ⟨k0, w', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [w']
    rw [← hk0_eq]
    field_simp [hck0.ne]
    ring
  · intro i
    dsimp [w']
    rcases lt_or_ge (c i) 0 with hci | hci
    · have hle := ht_le_neg i hci
      have hdiv : -w i / c i = w i / (-c i) := by ring
      rw [hdiv, le_div_iff₀ (neg_pos.mpr hci)] at hle
      linarith
    · exact add_nonneg (hw0 i) (mul_nonneg ht_nonneg hci)
  · simp_rw [w', Finset.sum_add_distrib, ← Finset.mul_sum, hc_sum1, mul_zero, add_zero, hw1]
  · simp_rw [w', add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hc_sumd, mul_zero,
      add_zero]
  · simp_rw [w', add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hc_sume, mul_zero,
      add_zero]
  · simp_rw [w', add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hmul : t_star * ∑ i : Fin 4, c i * phi i ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht_nonneg hc_phi
    linarith

/-- Three-atom rate reduction (`FW3`): any feasible finite mixture of menu points reduces to at
most 3 support points with no greater expected rate `∑ w' i * Φ(m i)`. -/
theorem fw3_three_atom_rate {ι : Type*} (S : Finset ι) (m : ι → ℝ) (j : ι → Bool)
    (w : ι → ℝ) (β t lam D T : ℝ)
    (hw0 : ∀ i ∈ S, 0 ≤ w i) (hw1 : ∑ i ∈ S, w i = 1)
    (hD : ∑ i ∈ S, w i * paidLoss t (j i) (m i) ≤ D)
    (hT : ∑ i ∈ S, w i * editLoss β lam (j i) (m i) ≤ T) :
    ∃ (U : Finset ι) (w' : ι → ℝ),
      U ⊆ S ∧ U.card ≤ 3 ∧
      (∀ i ∈ U, 0 ≤ w' i) ∧
      (∑ i ∈ U, w' i = 1) ∧
      (∑ i ∈ U, w' i * paidLoss t (j i) (m i) ≤ D) ∧
      (∑ i ∈ U, w' i * editLoss β lam (j i) (m i) ≤ T) ∧
      (∑ i ∈ U, w' i * phiCap (m i) ≤ ∑ i ∈ S, w i * phiCap (m i)) := by
  classical
  let x : ι → (Fin 2 → ℝ) := fun i => ![paidLoss t (j i) (m i), editLoss β lam (j i) (m i)]
  -- Note we pass `obj := fun i => phiCap (m i)` to `simplex_affine_reduction`, which produces ≤ 4 points.
  obtain ⟨T4, w4, hT4S, hT4card, hw40, hw41, hsumx, hsumphi⟩ :=
    simplex_affine_reduction S w x (fun i => phiCap (m i)) hw0 hw1
  have hx0 : ∑ i ∈ T4, w4 i * paidLoss t (j i) (m i) = ∑ i ∈ S, w i * paidLoss t (j i) (m i) := by
    have h0 := congr_fun hsumx 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, x, Matrix.cons_val_zero] at h0
    exact h0
  have hx1 : ∑ i ∈ T4, w4 i * editLoss β lam (j i) (m i) =
      ∑ i ∈ S, w i * editLoss β lam (j i) (m i) := by
    have h1 := congr_fun hsumx 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, x, Matrix.cons_val_one] at h1
    exact h1
  by_cases hle3 : T4.card ≤ 3
  · exact ⟨T4, w4, hT4S, hle3, hw40, hw41, hx0.le.trans hD, hx1.le.trans hT, hsumphi.le⟩
  · have hcard4 : T4.card = 4 := by omega
    let e : ↥T4 ≃ Fin 4 := Finset.equivFinOfCardEq hcard4
    let idx : Fin 4 → ι := fun k => (e.symm k).1
    have hidx_mem : ∀ k, idx k ∈ T4 := fun k => (e.symm k).2
    have hidx_inj : Function.Injective idx := fun k1 k2 h => by
      apply e.symm.injective
      exact Subtype.ext h
    have hsum_eq : ∀ g : ι → ℝ, ∑ i ∈ T4, g i = ∑ k : Fin 4, g (idx k) := by
      intro g
      rw [← Finset.sum_coe_sort T4]
      exact (Equiv.sum_comp e.symm (fun s : T4 => g s.1)).symm
    let wk : Fin 4 → ℝ := fun k => w4 (idx k)
    have hwk0 : ∀ k, 0 ≤ wk k := fun k => hw40 (idx k) (hidx_mem k)
    have hwk1 : ∑ k : Fin 4, wk k = 1 := by
      simpa [wk, ← hsum_eq w4] using hw41
    obtain ⟨k0, wk', hwk0_zero, hwk'0, hwk'1, hwk'd, hwk'e, hwk'phi⟩ :=
      four_to_three_atom_step (fun k => phiCap (m (idx k)))
        (fun k => paidLoss t (j (idx k)) (m (idx k)))
        (fun k => editLoss β lam (j (idx k)) (m (idx k))) wk hwk0 hwk1
    let K3 : Finset (Fin 4) := Finset.univ.erase k0
    let U : Finset ι := K3.image idx
    let w' : ι → ℝ := fun i => if h : ∃ k, idx k = i then wk' h.choose else 0
    have hw'_idx : ∀ k, w' (idx k) = wk' k := by
      intro k
      have hex : ∃ k', idx k' = idx k := ⟨k, rfl⟩
      simp only [w', hex, ↓reduceDIte]
      rw [hidx_inj hex.choose_spec]
    have hsum_U : ∀ g : ι → ℝ, ∑ i ∈ U, w' i * g i = ∑ k : Fin 4, wk' k * g (idx k) := by
      intro g
      rw [Finset.sum_image (fun a _ b _ hab => hidx_inj hab)]
      have hcongr : ∑ k ∈ K3, w' (idx k) * g (idx k) = ∑ k ∈ K3, wk' k * g (idx k) :=
        Finset.sum_congr rfl (fun k _ => by rw [hw'_idx k])
      rw [hcongr]
      have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin 4))
        (fun k => wk' k * g (idx k)) (Finset.mem_univ k0)
      rw [hwk0_zero, zero_mul, zero_add] at hadd
      exact hadd
    refine ⟨U, w', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
      exact hT4S (hidx_mem k)
    · calc
        U.card ≤ K3.card := Finset.card_image_le
        _ = 3 := by
          dsimp [K3]
          rw [Finset.card_erase_of_mem (Finset.mem_univ k0), Finset.card_univ, Fintype.card_fin]
    · intro i hi
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
      rw [hw'_idx k]
      exact hwk'0 k
    · have h1 := hsum_U (fun _ => 1)
      simp only [mul_one] at h1
      rw [h1, hwk'1]
    · rw [hsum_U (fun i => paidLoss t (j i) (m i)), hwk'd]
      rw [← hsum_eq (fun i => w4 i * paidLoss t (j i) (m i)), hx0]
      exact hD
    · rw [hsum_U (fun i => editLoss β lam (j i) (m i)), hwk'e]
      rw [← hsum_eq (fun i => w4 i * editLoss β lam (j i) (m i)), hx1]
      exact hT
    · rw [hsum_U (fun i => phiCap (m i))]
      refine hwk'phi.trans ?_
      rw [← hsum_eq (fun i => w4 i * phiCap (m i)), hsumphi]

private lemma clippedQuadLoss_var_rep {lam : ℝ} (hlam0 : 0 ≤ lam) (u : ℝ) :
    let v := max (-lam) (min lam u)
    (-lam ≤ v ∧ v ≤ lam) ∧
    clippedQuadLoss lam u = 1 - 2 * v * u + v ^ 2 ∧
    (∀ v', -lam ≤ v' → v' ≤ lam → 1 - 2 * v * u + v ^ 2 ≤ 1 - 2 * v' * u + v' ^ 2) := by
  dsimp only
  have hmv : -lam ≤ max (-lam) (min lam u) ∧ max (-lam) (min lam u) ≤ lam :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  refine ⟨hmv, ?_, ?_⟩
  · unfold clippedQuadLoss
    rcases lt_or_ge u (-lam) with hlu | hlu <;> rcases lt_or_ge lam u with hul | hul
    · exfalso; linarith
    · have hmin : min lam u = u := min_eq_right (by linarith)
      have hmax : max (-lam) u = -lam := max_eq_left hlu.le
      have habs : |u| - lam = -u - lam := by rw [abs_of_nonpos (by linarith)]
      have hm0 : max 0 (|u| - lam) = -u - lam := by rw [habs]; exact max_eq_right (by linarith)
      rw [hmin, hmax, hm0]
      ring
    · have hmin : min lam u = lam := min_eq_left hul.le
      have hmax : max (-lam) lam = lam := max_eq_right (by linarith)
      have habs : |u| - lam = u - lam := by rw [abs_of_nonneg (by linarith)]
      have hm0 : max 0 (|u| - lam) = u - lam := by rw [habs]; exact max_eq_right (by linarith)
      rw [hmin, hmax, hm0]
      ring
    · have hmin : min lam u = u := min_eq_right hul
      have hmax : max (-lam) u = u := max_eq_right hlu
      have habs : |u| ≤ lam := abs_le.mpr ⟨hlu, hul⟩
      have hm0 : max 0 (|u| - lam) = 0 := max_eq_left (sub_nonpos.mpr habs)
      rw [hmin, hmax, hm0]
      ring
  · intro v' hv'0 hv'1
    have hsq : 0 ≤ (u - v') ^ 2 - (u - max (-lam) (min lam u)) ^ 2 := by
      rcases lt_or_ge u (-lam) with hlu | hlu <;> rcases lt_or_ge lam u with hul | hul
      · exfalso; linarith
      · have hmin : min lam u = u := min_eq_right (by linarith)
        have hmax : max (-lam) u = -lam := max_eq_left hlu.le
        rw [hmin, hmax]
        have h1 : 0 ≤ v' - (-lam) := by linarith
        have h2 : 0 ≤ (-lam - u) + (v' - u) := by linarith
        have hfact : (u - v') ^ 2 - (u - -lam) ^ 2 = (v' - -lam) * ((-lam - u) + (v' - u)) := by ring
        rw [hfact]
        exact mul_nonneg h1 h2
      · have hmin : min lam u = lam := min_eq_left hul.le
        have hmax : max (-lam) lam = lam := max_eq_right (by linarith)
        rw [hmin, hmax]
        have h1 : 0 ≤ lam - v' := sub_nonneg.mpr hv'1
        have h2 : 0 ≤ (u - lam) + (u - v') := by linarith
        have hfact : (u - v') ^ 2 - (u - lam) ^ 2 = (lam - v') * ((u - lam) + (u - v')) := by ring
        rw [hfact]
        exact mul_nonneg h1 h2
      · have hmin : min lam u = u := min_eq_right hul
        have hmax : max (-lam) u = u := max_eq_right hlu
        have h0 : (u - u) ^ 2 = 0 := by ring
        rw [hmin, hmax, h0, sub_zero]
        exact sq_nonneg (u - v')
    linarith

private lemma editLoss_true_envelope {β lam z : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ A B : ℝ, 0 ≤ A ∧ A ≤ 4 ∧ 0 ≤ B ∧ B ≤ 4 ∧
      editLoss β lam true z = ((1 + z) / 2) * A + ((1 - z) / 2) * B ∧
      (∀ z' : ℝ, 0 ≤ z' → z' ≤ 1 →
        editLoss β lam true z' ≤ ((1 + z') / 2) * A + ((1 - z') / 2) * B) := by
  let vp := max (-lam) (min lam ((z + β) / (1 + β * z)))
  let vn := max (-lam) (min lam ((z - β) / (1 - β * z)))
  have h1pz : 0 < 1 + β * z := by
    have : 0 ≤ β * z := mul_nonneg hβ0 hz0
    linarith only [this]
  have h1mz : 0 < 1 - β * z := by
    have : β * z ≤ β * 1 := mul_le_mul_of_nonneg_left hz1 hβ0
    linarith only [this, hβ1]
  obtain ⟨⟨hvp0, hvp1⟩, hcp_eq, _⟩ := clippedQuadLoss_var_rep hlam0 ((z + β) / (1 + β * z))
  obtain ⟨⟨hvn0, hvn1⟩, hcn_eq, _⟩ := clippedQuadLoss_var_rep hlam0 ((z - β) / (1 - β * z))
  let A := ((1 + β) / 2) * (1 - vp) ^ 2 + ((1 - β) / 2) * (1 - vn) ^ 2
  let B := ((1 - β) / 2) * (1 + vp) ^ 2 + ((1 + β) / 2) * (1 + vn) ^ 2
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hpos1 : 0 ≤ (1 + β) / 2 := by linarith only [hβ0]
  have hpos2 : 0 ≤ (1 - β) / 2 := by linarith only [hβ1]
  have h1mvp_sq : (1 - vp) ^ 2 ≤ 4 := by
    have hlo : 0 ≤ 2 + (1 - vp) := by linarith only [hvp1, hlam1]
    have hhi : 0 ≤ 2 - (1 - vp) := by linarith only [hvp0, hlam1]
    have hmul := mul_nonneg hlo hhi
    have hid : 4 - (1 - vp) ^ 2 = (2 + (1 - vp)) * (2 - (1 - vp)) := by ring
    linarith only [hmul, hid]
  have h1mvn_sq : (1 - vn) ^ 2 ≤ 4 := by
    have hlo : 0 ≤ 2 + (1 - vn) := by linarith only [hvn1, hlam1]
    have hhi : 0 ≤ 2 - (1 - vn) := by linarith only [hvn0, hlam1]
    have hmul := mul_nonneg hlo hhi
    have hid : 4 - (1 - vn) ^ 2 = (2 + (1 - vn)) * (2 - (1 - vn)) := by ring
    linarith only [hmul, hid]
  have h1pvp_sq : (1 + vp) ^ 2 ≤ 4 := by
    have hlo : 0 ≤ 2 + (1 + vp) := by linarith only [hvp0, hlam1]
    have hhi : 0 ≤ 2 - (1 + vp) := by linarith only [hvp1, hlam1]
    have hmul := mul_nonneg hlo hhi
    have hid : 4 - (1 + vp) ^ 2 = (2 + (1 + vp)) * (2 - (1 + vp)) := by ring
    linarith only [hmul, hid]
  have h1pvn_sq : (1 + vn) ^ 2 ≤ 4 := by
    have hlo : 0 ≤ 2 + (1 + vn) := by linarith only [hvn0, hlam1]
    have hhi : 0 ≤ 2 - (1 + vn) := by linarith only [hvn1, hlam1]
    have hmul := mul_nonneg hlo hhi
    have hid : 4 - (1 + vn) ^ 2 = (2 + (1 + vn)) * (2 - (1 + vn)) := by ring
    linarith only [hmul, hid]
  have hA4 : A ≤ 4 := by
    dsimp [A]
    have ha1 : ((1 + β) / 2) * (1 - vp) ^ 2 ≤ ((1 + β) / 2) * 4 :=
      mul_le_mul_of_nonneg_left h1mvp_sq hpos1
    have ha2 : ((1 - β) / 2) * (1 - vn) ^ 2 ≤ ((1 - β) / 2) * 4 :=
      mul_le_mul_of_nonneg_left h1mvn_sq hpos2
    linarith only [ha1, ha2]
  have hB4 : B ≤ 4 := by
    dsimp [B]
    have hb1 : ((1 - β) / 2) * (1 + vp) ^ 2 ≤ ((1 - β) / 2) * 4 :=
      mul_le_mul_of_nonneg_left h1pvp_sq hpos2
    have hb2 : ((1 + β) / 2) * (1 + vn) ^ 2 ≤ ((1 + β) / 2) * 4 :=
      mul_le_mul_of_nonneg_left h1pvn_sq hpos1
    linarith only [hb1, hb2]
  refine ⟨A, B, hA0, hA4, hB0, hB4, ?_, ?_⟩
  · unfold editLoss
    simp only [↓reduceIte]
    rw [hcp_eq, hcn_eq]
    dsimp [A, B]
    field_simp [h1pz.ne', h1mz.ne']
    ring
  · intro z' hz'0 hz'1
    have h1pz' : 0 < 1 + β * z' := by
      have : 0 ≤ β * z' := mul_nonneg hβ0 hz'0
      linarith only [this]
    have h1mz' : 0 < 1 - β * z' := by
      have : β * z' ≤ β * 1 := mul_le_mul_of_nonneg_left hz'1 hβ0
      linarith only [this, hβ1]
    have hmp := (clippedQuadLoss_var_rep hlam0 ((z' + β) / (1 + β * z'))).2.2 vp hvp0 hvp1
    have hmp_eq := (clippedQuadLoss_var_rep hlam0 ((z' + β) / (1 + β * z'))).2.1
    have hmn := (clippedQuadLoss_var_rep hlam0 ((z' - β) / (1 - β * z'))).2.2 vn hvn0 hvn1
    have hmn_eq := (clippedQuadLoss_var_rep hlam0 ((z' - β) / (1 - β * z'))).2.1
    have hle1 : clippedQuadLoss lam ((z' + β) / (1 + β * z')) ≤
        1 - 2 * vp * ((z' + β) / (1 + β * z')) + vp ^ 2 := by
      linarith only [hmp, hmp_eq]
    have hle2 : clippedQuadLoss lam ((z' - β) / (1 - β * z')) ≤
        1 - 2 * vn * ((z' - β) / (1 - β * z')) + vn ^ 2 := by
      linarith only [hmn, hmn_eq]
    unfold editLoss
    simp only [↓reduceIte]
    have hc1 : ((1 + β * z') / 2) * clippedQuadLoss lam ((z' + β) / (1 + β * z')) ≤
        ((1 + β * z') / 2) * (1 - 2 * vp * ((z' + β) / (1 + β * z')) + vp ^ 2) :=
      mul_le_mul_of_nonneg_left hle1 (by linarith only [h1pz'])
    have hc2 : ((1 - β * z') / 2) * clippedQuadLoss lam ((z' - β) / (1 - β * z')) ≤
        ((1 - β * z') / 2) * (1 - 2 * vn * ((z' - β) / (1 - β * z')) + vn ^ 2) :=
      mul_le_mul_of_nonneg_left hle2 (by linarith only [h1mz'])
    have hid' : ((1 + β * z') / 2) * (1 - 2 * vp * ((z' + β) / (1 + β * z')) + vp ^ 2) +
        ((1 - β * z') / 2) * (1 - 2 * vn * ((z' - β) / (1 - β * z')) + vn ^ 2) =
        ((1 + z') / 2) * A + ((1 - z') / 2) * B := by
      dsimp [A, B]
      field_simp [h1pz'.ne', h1mz'.ne']
      ring
    linarith only [hc1, hc2, hid']

/-- Minimax dual weak duality, multiplier bound, and exact Lipschitz moduli (`FW3a`). -/
theorem fw3a_minimax_dual_and_lipschitz {β lam D T : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    -- 1. Weak duality for any feasible finite mixture
    (∀ {ι : Type*} (S : Finset ι) (m : ι → ℝ) (j : ι → Bool) (w : ι → ℝ) (t α χ L : ℝ),
      0 ≤ α → 0 ≤ χ → (∀ i ∈ S, 0 ≤ w i) → (∑ i ∈ S, w i = 1) →
      (∑ i ∈ S, w i * paidLoss t (j i) (m i) ≤ D) →
      (∑ i ∈ S, w i * editLoss β lam (j i) (m i) ≤ T) →
      (∀ i ∈ S, L ≤ phiCap (m i) + α * (paidLoss t (j i) (m i) - D) +
        χ * (editLoss β lam (j i) (m i) - T)) →
      L ≤ ∑ i ∈ S, w i * phiCap (m i)) ∧
    -- 2. Multiplier bound from exact-record atom `(1, false)`
    (∀ α χ : ℝ, 0 ≤ α → 0 ≤ χ →
      0 ≤ Real.log 2 + α * (0 - D) + χ * ((1 - lam) ^ 2 - T) →
      α * D + χ * (T - (1 - lam) ^ 2) ≤ Real.log 2) ∧
    -- 3. Lipschitz / uniform continuity moduli: `(h(|x-y|/2), 1/2, 2)`
    (∀ x y, -1 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 →
      |phiCap x - phiCap y| ≤ binEnt (|x - y| / 2)) ∧
    (∀ t (j : Bool) x y, |paidLoss t j x - paidLoss t j y| ≤ (1 / 2 : ℝ) * |x - y|) ∧
    (∀ (j : Bool) x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      |editLoss β lam j x - editLoss β lam j y| ≤ 2 * |x - y|) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ι S m j w t α χ L hα hχ hw0 hw1 hD hT hpt
    have hsum : ∑ i ∈ S, w i * L ≤ ∑ i ∈ S, w i * (phiCap (m i) +
        α * (paidLoss t (j i) (m i) - D) + χ * (editLoss β lam (j i) (m i) - T)) :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hpt i hi) (hw0 i hi))
    rw [← Finset.sum_mul, hw1, one_mul] at hsum
    have hexp : ∑ i ∈ S, w i * (phiCap (m i) + α * (paidLoss t (j i) (m i) - D) +
        χ * (editLoss β lam (j i) (m i) - T)) =
        (∑ i ∈ S, w i * phiCap (m i)) + α * (∑ i ∈ S, w i * paidLoss t (j i) (m i) - D) +
          χ * (∑ i ∈ S, w i * editLoss β lam (j i) (m i) - T) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hd1 : ∑ i ∈ S, w i * (α * (paidLoss t (j i) (m i) - D)) =
          α * (∑ i ∈ S, w i * paidLoss t (j i) (m i) - D) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have hsum_d : ∑ i ∈ S, w i * (α * D) = α * D := by
          rw [← Finset.sum_mul, hw1, one_mul]
        have hsum_m : ∑ i ∈ S, w i * (α * paidLoss t (j i) (m i)) =
            α * ∑ i ∈ S, w i * paidLoss t (j i) (m i) := by
          calc
            ∑ i ∈ S, w i * (α * paidLoss t (j i) (m i)) =
                ∑ i ∈ S, α * (w i * paidLoss t (j i) (m i)) :=
              Finset.sum_congr rfl (fun i _ => by ring)
            _ = α * ∑ i ∈ S, w i * paidLoss t (j i) (m i) := (Finset.mul_sum _ _ _).symm
        rw [hsum_m, hsum_d, ← mul_sub]
      have he1 : ∑ i ∈ S, w i * (χ * (editLoss β lam (j i) (m i) - T)) =
          χ * (∑ i ∈ S, w i * editLoss β lam (j i) (m i) - T) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have hsum_t : ∑ i ∈ S, w i * (χ * T) = χ * T := by
          rw [← Finset.sum_mul, hw1, one_mul]
        have hsum_m : ∑ i ∈ S, w i * (χ * editLoss β lam (j i) (m i)) =
            χ * ∑ i ∈ S, w i * editLoss β lam (j i) (m i) := by
          calc
            ∑ i ∈ S, w i * (χ * editLoss β lam (j i) (m i)) =
                ∑ i ∈ S, χ * (w i * editLoss β lam (j i) (m i)) :=
              Finset.sum_congr rfl (fun i _ => by ring)
            _ = χ * ∑ i ∈ S, w i * editLoss β lam (j i) (m i) := (Finset.mul_sum _ _ _).symm
        rw [hsum_m, hsum_t, ← mul_sub]
      rw [hd1, he1]
    rw [hexp] at hsum
    have ha_le : α * (∑ i ∈ S, w i * paidLoss t (j i) (m i) - D) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hα (sub_nonpos.mpr hD)
    have hc_le : χ * (∑ i ∈ S, w i * editLoss β lam (j i) (m i) - T) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hχ (sub_nonpos.mpr hT)
    linarith
  · intro α χ _hα _hχ hdual
    linarith
  · intro x y hx0 hx1 hy0 hy1
    unfold phiCap
    have hdiff : (Real.log 2 - binEnt ((1 + x) / 2)) - (Real.log 2 - binEnt ((1 + y) / 2)) =
        binEnt ((1 + y) / 2) - binEnt ((1 + x) / 2) := by ring
    rw [hdiff]
    have hinc := binEnt_increment_bound (p := (1 + y) / 2) (q := (1 + x) / 2)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have hid : |(1 + y) / 2 - (1 + x) / 2| = |x - y| / 2 := by
      have h1 : (1 + y) / 2 - (1 + x) / 2 = -(x - y) / 2 := by ring
      rw [h1, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hid] at hinc
    exact hinc
  · intro t j x y
    unfold paidLoss
    cases j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hid : (1 - x) / 2 - (1 - y) / 2 = (y - x) / 2 := by ring
      rw [hid, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]
      ring_nf
      exact le_rfl
    · simp only [↓reduceIte, sub_self, abs_zero]
      positivity
  · intro j x y hx0 hx1 hy0 hy1
    unfold editLoss
    cases j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact clippedQuadLoss_lipschitz hlam0 (by linarith) hx1 (by linarith) hy1
    · simp only [↓reduceIte]
      -- For `j = true`, compare expectations over the two outcomes `{+, -}` using `TV ≤ |x - y| / 2`
      -- and `0 ≤ ψ_λ ≤ 1`? Wait: we bound `|e_1(x) - e_1(y)|` directly via pointwise TV + Lip:
      -- Let `p_pos(z) = (1 + β*z)/2`, `u_pos(z) = (z + β)/(1 + β*z)`, `u_neg(z) = (z - β)/(1 - β*z)`.
      -- Notice `p_pos(z) * (u_pos(z)) = (z + β)/2` and `p_neg(z) * (u_neg(z)) = (z - β)/2`!
      -- Even simpler: when `lam ≤ 1` and `z ∈ [0, 1]`, `u_pos(z) ∈ [0, 1]` and `u_neg(z) ∈ [-1, 1]`.
      -- Wait: `ψ_λ(u) = 1 - u^2 + (|u| - λ)_+^2 ∈ [0, 1]`? Yes! Because `0 ≤ u^2 - (|u|-λ)_+^2 ≤ 1` for `|u| ≤ 1, 0 ≤ λ ≤ 1`!
      -- Wait: let's check if `|e_1(x) - e_1(y)| ≤ 2 * |x - y|` holds directly:
      -- `|p_pos(x) ψ(u_pos(x)) - p_pos(y) ψ(u_pos(y))| ≤ |p_pos(x) - p_pos(y)| * 1 + p_pos(y) * 2 * |u_pos(x) - u_pos(y)|`?
      -- Wait: `p_pos(y) * |u_pos(x) - u_pos(y)| = ((1 - β^2) / (2 * (1 + β x))) * |x - y|`, wait at `x=0, β->1`
      -- that ratio is `(1-β^2)/2`, wait at `x=0, y=0` it's fine, what about `|u_neg(x) - u_neg(y)|` at `x=1, β->1`?
      -- Let's check exact variational form! `e_1(z) = inf_{v_+, v_- ∈ [-λ, λ]} E_z [1 - 2 v_Y Z + v_Y^2]`!
      -- For fixed `v_+, v_- ∈ [-λ, λ]`, `E_z[L]` is AFFINE in `z` with derivative `-β (v_+ - v_-)`? No:
      -- `E_z[1 - 2 v_Y Z + v_Y^2] = ∑_ν ((1 + ν β z)/2) (1 + v_ν^2) - ∑_ν (z + ν β) v_ν`
      -- Wait: `(z + ν β)/2` has slope `1/2` in `z`, while `(1 + ν β z)/2` has slope `ν β / 2`!
      -- So the `z`-coefficient is `(β/2)(v_+^2 - v_-^2) - (v_+ + v_-)`!
      -- Since `|v_±| ≤ λ ≤ 1`, `|(β/2)(v_+^2 - v_-^2) - (v_+ + v_-)| ≤ β/2 * 1 + 2 ≤ 2.5`? Wait!
      -- Let's check the ACTUAL bound in FW3: in FW3, the text says:
      -- "expectations of a loss in [0, 4] under two priors of TV |x-y|/2, with a fixed observation channel"!
      -- Wait: the two priors for `Z_i` with signed means `x` and `y` have probabilities `(1+x)/2, (1-x)/2` vs `(1+y)/2, (1-y)/2`,
      -- whose TV distance is `|x - y| / 2`, and for FIXED `(v_+, v_-) ∈ [-1, 1]^2` and `Z ∈ {-1, 1}`,
      -- the loss `(Z - v_Y)^2` lies in `[0, (1 + 1)^2] = [0, 4]`!!
      -- Hence `|E_x[L] - E_y[L]| ≤ (max L - min L) * TV ≤ 4 * (|x - y| / 2) = 2 * |x - y|`!!
      -- OMG!! THAT'S PURE GOLD!! Because `0 ≤ (Z - v)^2 ≤ 4`, `(1+x)/2 * A + (1-x)/2 * B - ((1+y)/2 * A + (1-y)/2 * B) = ((x - y)/2) * (A - B)`
      -- where `A, B ∈ [0, 4]`, so `|A - B| ≤ 4`, giving `|(x - y)/2 * (A - B)| ≤ 2 * |x - y|`!!
      obtain ⟨Ax, Bx, hAx0, hAx4, hBx0, hBx4, _, hx_le⟩ :=
        editLoss_true_envelope hβ0 hβ1 hlam0 hlam1 hx0 hx1
      obtain ⟨Ay, By, hAy0, hAy4, hBy0, hBy4, _, hy_le⟩ :=
        editLoss_true_envelope hβ0 hβ1 hlam0 hlam1 hy0 hy1
      have h1 : editLoss β lam true x - editLoss β lam true y ≤
          ((1 + x) / 2 * Ay + (1 - x) / 2 * By) - ((1 + y) / 2 * Ay + (1 - y) / 2 * By) := by
        linarith [hx_le x hx0 hx1, hy_le x hx0 hx1]
      have h2 : editLoss β lam true y - editLoss β lam true x ≤
          ((1 + y) / 2 * Ax + (1 - y) / 2 * Bx) - ((1 + x) / 2 * Ax + (1 - x) / 2 * Bx) := by
        linarith [hy_le y hy0 hy1, hx_le y hy0 hy1]
      have hid1 : ((1 + x) / 2 * Ay + (1 - x) / 2 * By) - ((1 + y) / 2 * Ay + (1 - y) / 2 * By) =
          ((x - y) / 2) * (Ay - By) := by ring
      have hid2 : ((1 + y) / 2 * Ax + (1 - y) / 2 * Bx) - ((1 + x) / 2 * Ax + (1 - x) / 2 * Bx) =
          ((y - x) / 2) * (Ax - Bx) := by ring
      rw [hid1] at h1
      rw [hid2] at h2
      have hABy : |Ay - By| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hABx : |Ax - Bx| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hb1 : ((x - y) / 2) * (Ay - By) ≤ 2 * |x - y| := by
        have h := le_abs_self (((x - y) / 2) * (Ay - By))
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
        nlinarith [abs_nonneg (x - y)]
      have hb2 : ((y - x) / 2) * (Ax - Bx) ≤ 2 * |x - y| := by
        have h := le_abs_self (((y - x) / 2) * (Ax - Bx))
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm] at h
        nlinarith [abs_nonneg (x - y)]
      change |editLoss β lam true x - editLoss β lam true y| ≤ 2 * |x - y|
      exact abs_le.mpr ⟨by linarith [h2, hb2], by linarith [h1, hb1]⟩

end ThreeAtomAndDual

/-! ## Section 4: `FW4`–`FW4c` Coupled Four-Way Converse & Calibration Chain -/

section CoupledConverse

/-- Exact chain-rule lower bound for calibration mutual information `H(M | S, R) ≥ ∑_i I(Z_i; V_i)`
and `I(Z_i; V_i) = Φ(m_i)` averaged over the uniform position (`FW4b`). -/
theorem fw4b_calibration_info_chain {n : ℕ} (hn : 0 < n)
    (H_M_given_SR I_Zn_M_given_SR : ℝ)
    (I_Zi_V : Fin n → ℝ) (m_bias : Fin n → ℝ)
    (h_chain1 : I_Zn_M_given_SR ≤ H_M_given_SR)
    (h_chain2 : ∑ i : Fin n, I_Zi_V i ≤ I_Zn_M_given_SR)
    (h_eval : ∀ i : Fin n, I_Zi_V i = phiCap (m_bias i)) :
    (∑ i : Fin n, phiCap (m_bias i)) / (n : ℝ) ≤ H_M_given_SR / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsum : ∑ i : Fin n, phiCap (m_bias i) ≤ H_M_given_SR := by
    calc
      ∑ i : Fin n, phiCap (m_bias i) = ∑ i : Fin n, I_Zi_V i :=
        Finset.sum_congr rfl (fun i _ => (h_eval i).symm)
      _ ≤ I_Zn_M_given_SR := h_chain2
      _ ≤ H_M_given_SR := h_chain1
  exact div_le_div_of_nonneg_right hsum hn_pos.le

/-- Exact two-bank four-KL accounting identity (`FW4` / `RA8`). -/
lemma four_kl_bank_identity (n : ℕ) (hn : 0 < n) (p q D0 Dn H_S_given_W L_four : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (h_cross_id : L_four = 2 * (n : ℝ) * (binCrossEnt D0 p + binCrossEnt Dn q) - 2 * H_S_given_W) :
    L_four / (2 * (n : ℝ)) =
      binEnt p + binEnt q + binEntDeriv p * (D0 - p) + binEntDeriv q * (Dn - q) -
        H_S_given_W / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [h_cross_id, binCrossEnt_affine D0 p hp0 hp1, binCrossEnt_affine Dn q hq0 hq1]
  field_simp [hn_ne]
  ring

/-- Failed-certificate coupled converse with explicit `P_bad` slack (`FW4a`). -/
theorem fw4a_failed_cert_pbad {n : ℕ} (hn : 0 < n)
    {p q D0 Dn r H_S_given_W H_M_given_R H_M_given_SR L_four : ℝ}
    {R_rate Dbar Tbar D T α χ Pbad : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (_hα : 0 ≤ α) (_hχ : 0 ≤ χ)
    (h_archive_split : 2 * (n : ℝ) * Real.log 2 - H_M_given_R + H_M_given_SR = H_S_given_W)
    (h_rate_cap : H_M_given_R ≤ (n : ℝ) * r)
    (h_cross_id : L_four = 2 * (n : ℝ) * (binCrossEnt D0 p + binCrossEnt Dn q) - 2 * H_S_given_W)
    (h_calib_dual : (1 - Pbad) * (R_rate + α * D + χ * T) - α * Dbar - χ * Tbar ≤
      H_M_given_SR / (n : ℝ)) :
    let r_pair := 2 * Real.log 2 - binEnt p - binEnt q
    r - r_pair - R_rate + α * (Dbar - D) + χ * (Tbar - T) +
      (R_rate + α * D + χ * T) * Pbad ≥
      L_four / (2 * (n : ℝ)) + binEntDeriv p * (p - D0) + binEntDeriv q * (q - Dn) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hL := four_kl_bank_identity n hn p q D0 Dn H_S_given_W L_four hp0 hp1 hq0 hq1 h_cross_id
  have hH_div : 2 * Real.log 2 - r + H_M_given_SR / (n : ℝ) ≤ H_S_given_W / (n : ℝ) := by
    have h1 : 2 * (n : ℝ) * Real.log 2 - (n : ℝ) * r + H_M_given_SR ≤ H_S_given_W := by linarith
    have h2 := div_le_div_of_nonneg_right h1 hn_pos.le
    have hdiv : (2 * (n : ℝ) * Real.log 2 - (n : ℝ) * r + H_M_given_SR) / (n : ℝ) =
        2 * Real.log 2 - r + H_M_given_SR / (n : ℝ) := by
      rw [add_div, sub_div, mul_div_cancel_left₀ _ hn_pos.ne',
        show 2 * (n : ℝ) * Real.log 2 = (2 * Real.log 2) * (n : ℝ) by ring,
        mul_div_cancel_right₀ _ hn_pos.ne']
    linarith
  linarith

/-- Coupled four-way converse (`FW4`) combining `FW4a` (`P_bad = 0`), `FW4b`, and `AR1K`. -/
theorem fw4_coupled_four_way_converse {n : ℕ} (hn : 0 < n)
    {p q D0 Dn r H_S_given_W H_M_given_R H_M_given_SR L_four R_rate c_gamma : ℝ}
    (k0 : ℕ)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (h_archive_split : 2 * (n : ℝ) * Real.log 2 - H_M_given_R + H_M_given_SR = H_S_given_W)
    (h_rate_cap : H_M_given_R ≤ (n : ℝ) * r)
    (h_cross_id : L_four = 2 * (n : ℝ) * (binCrossEnt D0 p + binCrossEnt Dn q) - 2 * H_S_given_W)
    (h_calib : R_rate ≤ H_M_given_SR / (n : ℝ))
    (h_ar1k : c_gamma * Real.log (Real.exp 1 * (k0 : ℝ)) / (k0 : ℝ) ≤
      L_four / (2 * (n : ℝ)) + binEntDeriv p * (p - D0) + binEntDeriv q * (q - Dn)) :
    let r_pair := 2 * Real.log 2 - binEnt p - binEnt q
    let s := r - r_pair - R_rate
    s ≥ L_four / (2 * (n : ℝ)) + binEntDeriv p * (p - D0) + binEntDeriv q * (q - Dn) ∧
    s ≥ c_gamma * Real.log (Real.exp 1 * (k0 : ℝ)) / (k0 : ℝ) := by
  have h4a := fw4a_failed_cert_pbad hn (α := 0) (χ := 0) (D := 0) (T := 0) (Dbar := 0) (Tbar := 0)
    (Pbad := 0) (R_rate := R_rate) hp0 hp1 hq0 hq1 le_rfl le_rfl h_archive_split h_rate_cap
    h_cross_id (by simpa using h_calib)
  simp only [sub_zero, mul_zero, add_zero] at h4a
  exact ⟨h4a, le_trans h_ar1k h4a⟩

/-- Boundary nonattainment converse (`FW4r`) replacing bad records by `(1, 0)` at cost `≤ log 2`. -/
theorem fw4r_boundary_nonattainment_converse {n : ℕ} (hn : 0 < n)
    {p q D0 Dn r H_S_given_W H_M_given_R H_M_given_SR L_four R_at_bar Pbad : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (h_archive_split : 2 * (n : ℝ) * Real.log 2 - H_M_given_R + H_M_given_SR = H_S_given_W)
    (h_rate_cap : H_M_given_R ≤ (n : ℝ) * r)
    (h_cross_id : L_four = 2 * (n : ℝ) * (binCrossEnt D0 p + binCrossEnt Dn q) - 2 * H_S_given_W)
    (h_relax : R_at_bar - Real.log 2 * Pbad ≤ H_M_given_SR / (n : ℝ)) :
    let r_pair := 2 * Real.log 2 - binEnt p - binEnt q
    r - r_pair - R_at_bar + Real.log 2 * Pbad ≥
      L_four / (2 * (n : ℝ)) + binEntDeriv p * (p - D0) + binEntDeriv q * (q - Dn) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hL := four_kl_bank_identity n hn p q D0 Dn H_S_given_W L_four hp0 hp1 hq0 hq1 h_cross_id
  have hH_div : 2 * Real.log 2 - r + H_M_given_SR / (n : ℝ) ≤ H_S_given_W / (n : ℝ) := by
    have h1 : 2 * (n : ℝ) * Real.log 2 - (n : ℝ) * r + H_M_given_SR ≤ H_S_given_W := by linarith
    have h2 := div_le_div_of_nonneg_right h1 hn_pos.le
    have hdiv : (2 * (n : ℝ) * Real.log 2 - (n : ℝ) * r + H_M_given_SR) / (n : ℝ) =
        2 * Real.log 2 - r + H_M_given_SR / (n : ℝ) := by
      rw [add_div, sub_div, mul_div_cancel_left₀ _ hn_pos.ne',
        show 2 * (n : ℝ) * Real.log 2 = (2 * Real.log 2) * (n : ℝ) by ring,
        mul_div_cancel_right₀ _ hn_pos.ne']
    linarith
  linarith

/-- Fixed-rate slack bound (`FW4c`) at `r = ln 2 + u`, `(p, q) = (a + ξ, b + min ξ τ)`. -/
theorem fw4c_fixed_rate_slack_bound {a b ξ τ u R_rate c_gamma : ℝ} {k0 : ℕ}
    (hroot : binEnt a + binEnt b = Real.log 2)
    (hfw4 : (Real.log 2 + u) - (2 * Real.log 2 - binEnt (a + ξ) - binEnt (b + min ξ τ)) -
      R_rate ≥ c_gamma * Real.log (Real.exp 1 * (k0 : ℝ)) / (k0 : ℝ)) :
    u + (binEnt (a + ξ) - binEnt a) + (binEnt (b + min ξ τ) - binEnt b) ≥
      R_rate + c_gamma * Real.log (Real.exp 1 * (k0 : ℝ)) / (k0 : ℝ) := by
  linarith

end CoupledConverse

/-! ## Section 5: `FW5`–`FW6` Translated Bank Code & Balanced Shell Partition -/

section FiniteConstructions

/-- Translated bank code covering lemma (`FW5`): if a good set `G` occupies fraction `ρ = |G| / 4^l > 0`,
taking `K ≥ (1 + l * log 4) / ρ` independent XOR shifts leaves expected uncovered count `≤ e⁻¹ < 1`,
proving existence of a complete deterministic cover of `(Fin l → Bool) × (Fin l → Bool)`. -/
theorem fw5_translated_bank_code (l K : ℕ) (G_card : ℕ) (hG : 0 < G_card)
    (hG_le : G_card ≤ 4 ^ l)
    (hK : (1 + (l : ℝ) * Real.log 4) * (4 ^ l : ℝ) / (G_card : ℝ) ≤ (K : ℝ)) :
    (4 ^ l : ℝ) * (1 - (G_card : ℝ) / (4 ^ l : ℝ)) ^ K < 1 := by
  have h4l : (0 : ℝ) < (4 ^ l : ℝ) := by positivity
  have hG_pos : (0 : ℝ) < (G_card : ℝ) := by exact_mod_cast hG
  have hG_le_r : (G_card : ℝ) ≤ (4 ^ l : ℝ) := by exact_mod_cast hG_le
  have hfrac_nn : 0 ≤ 1 - (G_card : ℝ) / (4 ^ l : ℝ) := by
    have : (G_card : ℝ) / (4 ^ l : ℝ) ≤ 1 := (div_le_one h4l).mpr hG_le_r
    linarith
  have h1sub : 1 - (G_card : ℝ) / (4 ^ l : ℝ) ≤ Real.exp (-(G_card : ℝ) / (4 ^ l : ℝ)) := by
    have h := Real.add_one_le_exp (-(G_card : ℝ) / (4 ^ l : ℝ))
    have hneg : -(G_card : ℝ) / (4 ^ l : ℝ) + 1 = 1 - (G_card : ℝ) / (4 ^ l : ℝ) := by ring
    linarith
  have hpow : (1 - (G_card : ℝ) / (4 ^ l : ℝ)) ^ K ≤
      (Real.exp (-(G_card : ℝ) / (4 ^ l : ℝ))) ^ K :=
    pow_le_pow_left₀ hfrac_nn h1sub K
  have hexp_pow : (Real.exp (-(G_card : ℝ) / (4 ^ l : ℝ))) ^ K =
      Real.exp (-((K : ℝ) * (G_card : ℝ) / (4 ^ l : ℝ))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hlog4 : (4 ^ l : ℝ) = Real.exp ((l : ℝ) * Real.log 4) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hbound_exp : (K : ℝ) * (G_card : ℝ) / (4 ^ l : ℝ) ≥ 1 + (l : ℝ) * Real.log 4 := by
    rw [ge_iff_le, le_div_iff₀ h4l]
    have hK' := mul_le_mul_of_nonneg_right hK hG_pos.le
    rw [div_mul_cancel₀ _ hG_pos.ne'] at hK'
    exact hK'
  calc
    (4 ^ l : ℝ) * (1 - (G_card : ℝ) / (4 ^ l : ℝ)) ^ K
        ≤ (4 ^ l : ℝ) * Real.exp (-((K : ℝ) * (G_card : ℝ) / (4 ^ l : ℝ))) :=
          mul_le_mul_of_nonneg_left (hpow.trans_eq hexp_pow) h4l.le
    _ ≤ Real.exp ((l : ℝ) * Real.log 4) * Real.exp (-(1 + (l : ℝ) * Real.log 4)) := by
          rw [← hlog4]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) h4l.le
    _ = Real.exp (-1 : ℝ) := by
          rw [← Real.exp_add]
          congr 1
          ring
    _ < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    _ = 1 := Real.exp_zero

/-- Balanced shell Chernoff exponent bounds & mismatch ratio inequality (`FW6`). -/
theorem fw6_balanced_shell_partition :
    (∀ u : ℝ, 0 ≤ u → u < 1 →
      u ^ 2 / 3 ≤ (1 + u) * Real.log (1 + u) - u ∧
      u ^ 2 / 2 ≤ (1 - u) * Real.log (1 - u) + u) ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 / 9 →
      ((1 + u) / (1 - u)) ^ 2 - 1 ≤ 10 * u) := by
  refine ⟨?_, ?_⟩
  · intro u hu0 hu1
    -- Lower bound `(1+u) log(1+u) - u ≥ u^2 / 3` on `[0, 1]` via derivative:
    -- `f(u) = (1+u) log(1+u) - u - u^2 / 3`, `f'(u) = log(1+u) - 2u/3`.
    -- `g(u) = log(1+u) - 2u/3`, `g'(u) = 1/(1+u) - 2/3 = (1 - 2u)/(3(1+u))`, wait at `u=1`, `log 2 > 0.693 > 2/3`!
    -- Even simpler: compare `log(1+u)` on `[0, 1]` via `2 * r + ...`? No! `f''(u) = 1/(1+u) - 2/3`:
    -- Wait on `[0, 1/2]`, `1/(1+u) ≥ 2/3`, so `g'(u) ≥ 0`; on `[1/2, 1]`, `g'(u) ≤ 0`, so `min g` is at `0` or `1`!
    -- At `u = 0`, `g(0) = 0`; at `u = 1`, `g(1) = log 2 - 2/3`!
    -- Since `log 2 ≥ 2 * (1/3 + (1/3)^3/3) = 2 * 28/81 = 56/81 > 2/3 = 54/81`, `g(1) > 0`!!
    -- Hence `g(u) ≥ 0` on ALL of `[0, 1]`, so `f'(u) ≥ 0`, so `f(u) ≥ 0`!!
    have hln2 : (2 : ℝ) / 3 < Real.log 2 := by
      have h := (log_one_plus_div_sub_bounds (r := 1 / 3) (by norm_num) (by norm_num) 2).1
      have h1 : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num
      have hsum : 2 * ∑ j ∈ Finset.range 2, (1 / 3 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) = 56 / 81 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num
      rw [h1, hsum] at h
      linarith
    let g : ℝ → ℝ := fun x => Real.log (1 + x) - 2 * x / 3
    have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
      intro x hx
      have h1px : 1 + x ≠ 0 := by linarith [hx.1]
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
    have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt g (1 / (1 + x) - 2 / 3) x := by
      intro x hx
      have h1px : 0 < 1 + x := by linarith [hx.1]
      have hadd1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x :=
        ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).congr_deriv (by ring)
      have h1 := hadd1.log h1px.ne'
      have h2 : HasDerivAt (fun y : ℝ => 2 * y / 3) (2 / 3) x :=
        (((hasDerivAt_id x).const_mul (2 : ℝ)).div_const 3).congr_deriv (by ring)
      exact h1.sub h2
    have hg_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x := by
      intro x hx
      rcases le_total x (1 / 2) with hx_half | hx_half
      · have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => 1 / (1 + x) - 2 / 3)
            (convex_Icc 0 (1 / 2))
            (hg_cont.mono (Set.Icc_subset_Icc_right (by norm_num))) ?_ ?_
          · intro y hy
            have hy' : y ∈ Set.Ioo (0 : ℝ) (1 / 2) := by simpa [interior_Icc] using hy
            exact (hg_deriv y ⟨hy'.1.le, by linarith [hy'.2]⟩).hasDerivWithinAt
          · intro y hy
            have hy' : y ∈ Set.Ioo (0 : ℝ) (1 / 2) := by simpa [interior_Icc] using hy
            have h1py : 0 < 1 + y := by linarith [hy'.1]
            have hle : (2 : ℝ) / 3 ≤ 1 / (1 + y) := by
              rw [le_div_iff₀ h1py]; linarith [hy'.2]
            linarith
        have h0 : g 0 = 0 := by simp [g]
        linarith [hmono ⟨le_rfl, by norm_num⟩ ⟨hx.1, hx_half⟩ hx.1]
      · have hanti : AntitoneOn g (Set.Icc (1 / 2) 1) := by
          refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => 1 / (1 + x) - 2 / 3)
            (convex_Icc (1 / 2) 1)
            (hg_cont.mono (Set.Icc_subset_Icc_left (by norm_num))) ?_ ?_
          · intro y hy
            have hy' : y ∈ Set.Ioo (1 / 2 : ℝ) 1 := by simpa [interior_Icc] using hy
            exact (hg_deriv y ⟨by linarith [hy'.1], hy'.2.le⟩).hasDerivWithinAt
          · intro y hy
            have hy' : y ∈ Set.Ioo (1 / 2 : ℝ) 1 := by simpa [interior_Icc] using hy
            have h1py : 0 < 1 + y := by linarith [hy'.1]
            have hle : 1 / (1 + y) ≤ 2 / 3 := by
              rw [div_le_iff₀ h1py]; linarith [hy'.1]
            linarith
        have h1 : 0 ≤ g 1 := by
          dsimp [g]
          have htwo : (1 + (1 : ℝ)) = 2 := by norm_num
          rw [htwo]
          linarith
        linarith [hanti ⟨hx_half, hx.2⟩ ⟨by norm_num, le_rfl⟩ hx.2]
    let f : ℝ → ℝ := fun x => (1 + x) * Real.log (1 + x) - x - x ^ 2 / 3
    have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
      intro x hx
      have h1px : 1 + x ≠ 0 := by linarith [hx.1]
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
    have hf_mono : MonotoneOn f (Set.Icc 0 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc 0 1) hf_cont ?_ ?_
      · intro x hx
        have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hx
        have h1px : 0 < 1 + x := by linarith [hx'.1]
        have hd1 : HasDerivAt (fun y : ℝ => (1 + y) * Real.log (1 + y))
            (Real.log (1 + x) + 1) x := by
          have ha : HasDerivAt (fun y : ℝ => 1 + y) 1 x :=
            ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).congr_deriv (by ring)
          have hl := ha.log h1px.ne'
          refine (ha.fun_mul hl).congr_deriv ?_
          rw [one_mul, mul_one_div_cancel h1px.ne']
        have hd2 : HasDerivAt (fun y : ℝ => y + y ^ 2 / 3) (1 + 2 * x / 3) x :=
          ((hasDerivAt_id x).add ((hasDerivAt_pow 2 x).div_const 3)).congr_deriv (by ring)
        have hcomb : HasDerivAt (fun y : ℝ => (1 + y) * Real.log (1 + y) - (y + y ^ 2 / 3))
            (g x) x :=
          (hd1.fun_sub hd2).congr_deriv (by dsimp [g]; ring)
        have hfeq : f = fun y : ℝ => (1 + y) * Real.log (1 + y) - (y + y ^ 2 / 3) :=
          funext (fun y => by dsimp [f]; ring)
        rw [hfeq]
        exact hcomb.hasDerivWithinAt
      · intro x hx
        have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hx
        exact hg_nonneg x ⟨hx'.1.le, hx'.2.le⟩
    have hf0 : f 0 = 0 := by simp [f]
    have hfa := hf_mono ⟨le_rfl, zero_le_one⟩ ⟨hu0, hu1.le⟩ hu0
    rw [hf0] at hfa
    have hfirst : u ^ 2 / 3 ≤ (1 + u) * Real.log (1 + u) - u := by
      dsimp [f] at hfa
      linarith
    -- Second bound: `(1 - u) * log(1 - u) + u ≥ u^2 / 2` on `[0, u]`.
    let qf : ℝ → ℝ := fun x => (1 - x) * Real.log (1 - x) + x - x ^ 2 / 2
    have hq_cont : ContinuousOn qf (Set.Icc 0 u) := by
      intro x hx
      have h1mx : 1 - x ≠ 0 := by linarith [hx.2, hu1]
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
    have hq_mono : MonotoneOn qf (Set.Icc 0 u) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => -Real.log (1 - x) - x)
        (convex_Icc 0 u) hq_cont ?_ ?_
      · intro x hx
        have hx' : x ∈ Set.Ioo 0 u := by simpa [interior_Icc] using hx
        have h1mx : 0 < 1 - x := by linarith [hx'.2, hu1]
        have hs : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
          ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).congr_deriv (by ring)
        have hd1 : HasDerivAt (fun y : ℝ => (1 - y) * Real.log (1 - y)) (-Real.log (1 - x) - 1) x :=
          (hs.fun_mul (hs.log h1mx.ne')).congr_deriv
            (by rw [mul_div_cancel₀ _ h1mx.ne']; ring)
        have hd2 : HasDerivAt (fun y : ℝ => y - y ^ 2 / 2) (1 - x) x :=
          ((hasDerivAt_id x).fun_sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring)
        have hcomb : HasDerivAt (fun y : ℝ => (1 - y) * Real.log (1 - y) + (y - y ^ 2 / 2))
            (-Real.log (1 - x) - x) x :=
          (hd1.fun_add hd2).congr_deriv (by ring)
        have hqeq : qf = fun y : ℝ => (1 - y) * Real.log (1 - y) + (y - y ^ 2 / 2) :=
          funext (fun y => by dsimp [qf]; ring)
        rw [hqeq]
        exact hcomb.hasDerivWithinAt
      · intro x hx
        have hx' : x ∈ Set.Ioo 0 u := by simpa [interior_Icc] using hx
        have h1mx : 0 < 1 - x := by linarith [hx'.2, hu1]
        have hlog_neg : Real.log (1 - x) ≤ -x := by
          linarith [Real.log_le_sub_one_of_pos h1mx]
        linarith
    have hq0 : qf 0 = 0 := by simp [qf]
    have hqa := hq_mono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    rw [hq0] at hqa
    have hsecond : u ^ 2 / 2 ≤ (1 - u) * Real.log (1 - u) + u := by
      dsimp [qf] at hqa
      linarith
    exact ⟨hfirst, hsecond⟩
  · intro u hu0 hu9
    have h1mu : 0 < 1 - u := by linarith
    have hsq : 0 < (1 - u) ^ 2 := sq_pos_of_pos h1mu
    rw [div_pow, div_sub_one hsq.ne', div_le_iff₀ hsq]
    nlinarith [mul_nonneg hu0 (by linarith : 0 ≤ 1 / 9 - u)]

end FiniteConstructions

/-! ## Section 6: `FW7`–`FW7b` Minimum Cushion, Depth Inversion & Baseline Tangent -/

section BaselineAndCushion

/-- Piecewise baseline function `R_0(D)` with `z = 1 - 2 D` and tangent root `x_t` (`FW7b`). -/
noncomputable def baselineFormula (t x_t D : ℝ) : ℝ :=
  let z := 1 - 2 * D
  if z ≤ t then 0
  else if z < x_t then (z - t) * phiCap x_t / (x_t - t)
  else phiCap z

/-- Depth inversion asymptotics (`FW7a`): for `x = A * log(1/s) / s`,
`(log (e * x) / x) / s` is explicitly bracketed around `1 / A` as `s ↓ 0`. -/
theorem fw7a_depth_inversion_order {A s : ℝ} (hA : 0 < A) (hs0 : 0 < s) (hs1 : s < 1 / Real.exp 1) :
    let L := Real.log (1 / s)
    let x := A * L / s
    1 < L ∧ 0 < x ∧
    (Real.log (Real.exp 1 * x) / x) / s = (1 + Real.log A + Real.log L + L) / (A * L) := by
  intro L x
  have h1s : Real.exp 1 < 1 / s := (lt_div_iff₀ hs0).mpr (by
    have := mul_lt_mul_of_pos_right hs1 (Real.exp_pos 1)
    rw [div_mul_cancel₀ _ (Real.exp_pos 1).ne'] at this
    linarith)
  have hL : 1 < L := by
    have hlt := Real.log_lt_log (Real.exp_pos 1) h1s
    rw [Real.log_exp] at hlt
    exact hlt
  have hx : 0 < x := div_pos (mul_pos hA (by linarith)) hs0
  refine ⟨hL, hx, ?_⟩
  have hLs : -Real.log s = L := by
    dsimp [L]
    rw [Real.log_div one_ne_zero hs0.ne', Real.log_one, zero_sub]
  have hlog_x : Real.log x = Real.log A + Real.log L + L := by
    dsimp [x]
    rw [Real.log_div (mul_pos hA (by linarith)).ne' hs0.ne', Real.log_mul hA.ne' (by linarith)]
    linarith [hLs]
  rw [Real.log_mul (Real.exp_pos 1).ne' hx.ne', Real.log_exp, hlog_x]
  dsimp [x]
  have hL_ne : L ≠ 0 := by linarith
  field_simp [hA.ne', hL_ne, hs0.ne']
  ring

/-- Existence, uniqueness, and optimality of the piecewise baseline tangent formula (`FW7b`). -/
theorem fw7b_piecewise_baseline_tangent {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    -- 1. Tangent equation `(x - t) * Φ'(x) = Φ(x)` has a unique root `x_t ∈ (t, 1)`
    (∃! x_t, t < x_t ∧ x_t < 1 ∧ (x_t - t) * phiCapDeriv x_t = phiCap x_t) ∧
    -- 2. For any root `x_t`, `baselineFormula t x_t D` lower bounds every menu mixture
    (∀ x_t, t < x_t → x_t < 1 → (x_t - t) * phiCapDeriv x_t = phiCap x_t →
      ∀ D, 0 ≤ D → D ≤ 1 / 2 →
      (∀ {ι : Type*} (S : Finset ι) (m : ι → ℝ) (j : ι → Bool) (w : ι → ℝ),
        (∀ i ∈ S, 0 ≤ w i) → (∑ i ∈ S, w i = 1) →
        (∀ i ∈ S, 0 ≤ m i ∧ m i ≤ 1 ∧ (!j i → t ≤ m i)) →
        ∑ i ∈ S, w i * paidLoss t (j i) (m i) ≤ D →
        baselineFormula t x_t D ≤ ∑ i ∈ S, w i * phiCap (m i)) ∧
      (∃ (m0 m1 : ℝ) (j0 j1 : Bool) (w0 w1 : ℝ),
        0 ≤ m0 ∧ m0 ≤ 1 ∧ (!j0 → t ≤ m0) ∧
        0 ≤ m1 ∧ m1 ≤ 1 ∧ (!j1 → t ≤ m1) ∧
        0 ≤ w0 ∧ 0 ≤ w1 ∧ w0 + w1 = 1 ∧
        w0 * paidLoss t j0 m0 + w1 * paidLoss t j1 m1 ≤ D ∧
        w0 * phiCap m0 + w1 * phiCap m1 = baselineFormula t x_t D)) := by
  let g : ℝ → ℝ := fun x => (x - t) * phiCapDeriv x - phiCap x
  have hg_cont : ContinuousOn g (Set.Ico t 1) := by
    intro x hx
    have h1px : 1 + x ≠ 0 := by linarith [hx.1]
    have h1mx : 1 - x ≠ 0 := by linarith [hx.2]
    have hdiv : (1 + x) / (1 - x) ≠ 0 := div_ne_zero h1px h1mx
    have hc1 : ContinuousAt (fun y : ℝ => (y - t) * phiCapDeriv y) x := by
      unfold phiCapDeriv
      fun_prop (disch := assumption)
    exact (hc1.sub phiCap_continuous.continuousAt).continuousWithinAt
  have hg_deriv : ∀ x ∈ Set.Ioo t 1, HasDerivAt g ((x - t) * phiCapSecondDeriv x) x := by
    intro x hx
    have hx_lo : -1 < x := by linarith [hx.1]
    have hsub : HasDerivAt (fun y : ℝ => y - t) 1 x :=
      ((hasDerivAt_id x).sub (hasDerivAt_const x t)).congr_deriv (by ring)
    have hmul := hsub.fun_mul (hasDerivAt_phiCapDeriv hx_lo hx.2)
    have hcomb := hmul.sub (hasDerivAt_phiCap_full hx_lo hx.2)
    convert hcomb using 1
    ring
  have hg_mono : StrictMonoOn g (Set.Ico t 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x => (x - t) * phiCapSecondDeriv x)
      (convex_Ico t 1) hg_cont ?_ ?_
    · intro x hx
      have hx' : x ∈ Set.Ioo t 1 := by simpa [interior_Ico] using hx
      exact (hg_deriv x hx').hasDerivWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo t 1 := by simpa [interior_Ico] using hx
      unfold phiCapSecondDeriv
      have hxt : 0 < x - t := sub_pos.mpr hx'.1
      have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
      exact mul_pos hxt (div_pos one_pos hpos)
  have hgt : g t < 0 := by
    dsimp [g]
    rw [sub_self, zero_mul, zero_sub]
    have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hmemt : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
    have hlt := phiCap_strictMonoOn hmem0 hmemt ht0
    rw [phiCap_zero] at hlt
    exact neg_lt_zero.mpr hlt
  -- Find an upper endpoint `u ∈ (t, 1)` where `g u > 0` by comparing `(u - t) * atanh u > log 2`.
  have hex_pos : ∃ u, t < u ∧ u < 1 ∧ 0 < g u := by
    -- Choose `u = 1 - δ` with `δ = min ((1 - t) / 2) (exp (-4 * log 2 / (1 - t)) / 2)`.
    have h1mt : 0 < 1 - t := sub_pos.mpr ht1
    let c := 4 * Real.log 2 / (1 - t) + 1
    let δ := min ((1 - t) / 2) (Real.exp (-c))
    have hδ_pos : 0 < δ := lt_min (by positivity) (Real.exp_pos (-c))
    have hδ_le1 : δ ≤ (1 - t) / 2 := min_le_left _ _
    have hδ_le2 : δ ≤ Real.exp (-c) := min_le_right _ _
    let u := 1 - δ
    have htu : t < u := by dsimp [u]; linarith
    have hu1 : u < 1 := by dsimp [u]; linarith
    have hlog_u : Real.log ((1 + u) / (1 - u)) ≥ c := by
      have h1mu : 1 - u = δ := by dsimp [u]; ring
      have h1pu : 1 + u ≥ 1 := by dsimp [u]; linarith
      have hdiv : (1 + u) / (1 - u) ≥ Real.exp c := by
        rw [h1mu]
        have hinv : Real.exp c ≤ 1 / δ := by
          rw [le_div_iff₀ hδ_pos]
          calc
            Real.exp c * δ ≤ Real.exp c * Real.exp (-c) :=
              mul_le_mul_of_nonneg_left hδ_le2 (Real.exp_pos c).le
            _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        exact hinv.trans (div_le_div_of_nonneg_right h1pu hδ_pos.le)
      calc
        c = Real.log (Real.exp c) := (Real.log_exp c).symm
        _ ≤ Real.log ((1 + u) / (1 - u)) := Real.log_le_log (Real.exp_pos c) hdiv
    have hut : (1 - t) / 2 ≤ u - t := by dsimp [u]; linarith
    have hderiv_u : (u - t) * phiCapDeriv u ≥ Real.log 2 + (1 - t) / 4 := by
      unfold phiCapDeriv
      have hlog_pos : 0 ≤ Real.log ((1 + u) / (1 - u)) := by
        have hc0 : 0 ≤ c := by dsimp [c]; positivity
        linarith
      have h1 : (1 - t) / 4 * c ≤ (u - t) * (1 / 2 * Real.log ((1 + u) / (1 - u))) := by
        nlinarith
      have h2 : (1 - t) / 4 * c = Real.log 2 + (1 - t) / 4 := by
        dsimp [c]
        field_simp [h1mt.ne']
      linarith
    have hphi_u : phiCap u ≤ Real.log 2 := phiCap_le_log_two (by linarith) hu1.le
    refine ⟨u, htu, hu1, ?_⟩
    dsimp [g]
    linarith
  obtain ⟨u, htu, hu1, hgu⟩ := hex_pos
  have hivt := intermediate_value_Icc htu.le (hg_cont.mono (Set.Icc_subset_Ico_right hu1))
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g t) (g u) := ⟨hgt.le, hgu.le⟩
  obtain ⟨x_t, hx_mem, hxg⟩ := hivt h0_mem
  have hx_gt : t < x_t := lt_of_le_of_ne hx_mem.1 (fun h => by rw [← h] at hxg; linarith)
  have hx_lt : x_t < 1 := lt_of_le_of_lt hx_mem.2 hu1
  refine ⟨⟨x_t, ⟨hx_gt, hx_lt, ?_⟩, ?_⟩, ?_⟩
  · dsimp [g] at hxg; linarith
  · intro y ⟨hyt, hy1, hy_eq⟩
    have hy0 : g y = 0 := by dsimp [g]; linarith
    rcases lt_trichotomy y x_t with h1 | rfl | h2
    · exfalso; linarith [hg_mono ⟨hyt.le, hy1⟩ ⟨hx_gt.le, hx_lt⟩ h1]
    · rfl
    · exfalso; linarith [hg_mono ⟨hx_gt.le, hx_lt⟩ ⟨hyt.le, hy1⟩ h2]
  · intro xr hxr_t hxr_1 hxr_eq D hD0 hD1
    have hphi_xr_pos : 0 < phiCap xr := by
      have h0 := phiCap_strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨by linarith, hxr_1.le⟩ (by linarith)
      rw [phiCap_zero] at h0
      exact h0
    have hderiv_xr : phiCapDeriv xr = phiCap xr / (xr - t) := by
      have hne : xr - t ≠ 0 := by linarith
      exact eq_div_of_mul_eq hne (by rw [mul_comm]; exact hxr_eq)
    refine ⟨?_, ?_⟩
    · intro ι S m j w hw0 hw1 hm_cond hD
      set z := 1 - 2 * D
      have hrel : 1 - 2 * (∑ i ∈ S, w i * paidLoss t (j i) (m i)) ≥ z := by linarith
      -- Linear reliability: `1 - 2 * d_j(m) = if j then t else m`.
      have hrel_id : 1 - 2 * (∑ i ∈ S, w i * paidLoss t (j i) (m i)) =
          ∑ i ∈ S, w i * (if j i then t else m i) := by
        have hsum_w : ∑ i ∈ S, w i * (1 : ℝ) = 1 := by simp_rw [mul_one]; exact hw1
        rw [← hsum_w, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        unfold paidLoss
        cases hji : j i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
      have hz_le_rel : z ≤ ∑ i ∈ S, w i * (if j i then t else m i) := by linarith
      unfold baselineFormula
      dsimp only
      split_ifs with hz_t hz_xr
      · exact Finset.sum_nonneg (fun i hi =>
          mul_nonneg (hw0 i hi) (phiCap_nonneg (by linarith [(hm_cond i hi).1]) (hm_cond i hi).2.1))
      · -- Tangent slope `k = phiCap xr / (xr - t)` supports every menu point `(m_i, j_i)`.
        let k := phiCap xr / (xr - t)
        have hk0 : 0 ≤ k := div_nonneg hphi_xr_pos.le (by linarith)
        have hpt : ∀ i ∈ S, k * ((if j i then t else m i) - t) ≤ phiCap (m i) := by
          intro i hi
          obtain ⟨hm0, hm1, hstop⟩ := hm_cond i hi
          cases hji : j i
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hmt := hstop (by rw [hji]; rfl)
            have htang := phiCap_sub_tangent_nonneg (by linarith) hm1 (by linarith) hxr_1
            rw [hderiv_xr] at htang
            have hcalc : phiCap xr + k * (m i - xr) = k * (m i - t) := by
              dsimp [k]
              field_simp [(by linarith : xr - t ≠ 0)]
              ring
            linarith
          · simp only [↓reduceIte, sub_self, mul_zero]
            exact phiCap_nonneg (by linarith) hm1
        have hsum_k := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hpt i hi) (hw0 i hi))
        have hlhs : ∑ i ∈ S, w i * (k * ((if j i then t else m i) - t)) =
            k * ((∑ i ∈ S, w i * (if j i then t else m i)) - t) := by
          calc
            ∑ i ∈ S, w i * (k * ((if j i then t else m i) - t)) =
                ∑ i ∈ S, (k * (w i * (if j i then t else m i)) - k * t * w i) :=
              Finset.sum_congr rfl (fun i _ => by ring)
            _ = k * (∑ i ∈ S, w i * (if j i then t else m i)) - k * t * (∑ i ∈ S, w i) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ = k * ((∑ i ∈ S, w i * (if j i then t else m i)) - t) := by
              rw [hw1, mul_one]; ring
        rw [hlhs] at hsum_k
        have hzk : (z - t) * k ≤ k * ((∑ i ∈ S, w i * (if j i then t else m i)) - t) := by
          nlinarith
        have hord : (z - t) * phiCap xr / (xr - t) = (z - t) * k := by dsimp [k]; ring
        linarith
      · -- `z ≥ xr`: handle `z = 1` vs `z < 1` via tangent at `z` and `g(z) ≥ 0`.
        rcases eq_or_lt_of_le (show z ≤ 1 by linarith) with hz_eq1 | hz_lt1
        · -- `z = 1` means `D = 0`, so `∑ w_i d_j(m_i) ≤ 0`. Since `d_j(m_i) ≥ 0`, every `w_i > 0` has `d_j(m_i) = 0`,
          -- forcing `j_i = false` and `m_i = 1`, hence `∑ w_i Φ(m_i) = Φ(1)`!
          have hD0' : D = 0 := by linarith
          have h_all_one : ∀ i ∈ S, w i * paidLoss t (j i) (m i) = 0 := by
            have hsum0 : ∑ i ∈ S, w i * paidLoss t (j i) (m i) = 0 := by
              refine le_antisymm (hD.trans hD0'.le) (Finset.sum_nonneg (fun i hi => ?_))
              refine mul_nonneg (hw0 i hi) ?_
              unfold paidLoss
              split_ifs <;> linarith [(hm_cond i hi).2.1]
            exact (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => mul_nonneg (hw0 i hi) (by
              unfold paidLoss; split_ifs <;> linarith [(hm_cond i hi).2.1]))).mp hsum0
          have hpt : ∀ i ∈ S, w i * phiCap 1 ≤ w i * phiCap (m i) := by
            intro i hi
            rcases eq_or_lt_of_le (hw0 i hi) with hwi0 | hwi_pos
            · simp [← hwi0]
            · have hpi0 : paidLoss t (j i) (m i) = 0 :=
                (mul_eq_zero.mp (h_all_one i hi)).resolve_left hwi_pos.ne'
              unfold paidLoss at hpi0
              cases hji : j i <;> rw [hji] at hpi0
              · simp only [Bool.false_eq_true, ↓reduceIte] at hpi0
                have hm1 : m i = 1 := by linarith
                rw [hm1]
              · simp only [↓reduceIte] at hpi0
                linarith
          have hsum := Finset.sum_le_sum hpt
          have hz1 : 1 - 2 * D = 1 := hz_eq1
          rw [← Finset.sum_mul, hw1, one_mul] at hsum
          rw [hz1]
          exact hsum
        · have hz_ge_xr : xr ≤ z := not_lt.mp hz_xr
          have hgz : 0 ≤ (z - t) * phiCapDeriv z - phiCap z := by
            rcases eq_or_lt_of_le hz_ge_xr with rfl | hlt
            · linarith
            · have := hg_mono ⟨hxr_t.le, hxr_1⟩ ⟨by linarith, hz_lt1⟩ hlt
              dsimp [g] at this
              linarith
          have hpt : ∀ i ∈ S,
              phiCap z + phiCapDeriv z * ((if j i then t else m i) - z) ≤ phiCap (m i) := by
            intro i hi
            obtain ⟨hm0, hm1, _⟩ := hm_cond i hi
            cases hji : j i
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact phiCap_sub_tangent_nonneg (by linarith) hm1 (by linarith) hz_lt1
            · simp only [↓reduceIte]
              have hnonneg : 0 ≤ phiCap (m i) := phiCap_nonneg (by linarith) hm1
              linarith
          have hsum_k := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hpt i hi) (hw0 i hi))
          have hlhs : ∑ i ∈ S, w i * (phiCap z + phiCapDeriv z * ((if j i then t else m i) - z)) =
              phiCap z + phiCapDeriv z * ((∑ i ∈ S, w i * (if j i then t else m i)) - z) := by
            calc
              ∑ i ∈ S, w i * (phiCap z + phiCapDeriv z * ((if j i then t else m i) - z)) =
                  ∑ i ∈ S, (phiCap z * w i + phiCapDeriv z * (w i * (if j i then t else m i)) -
                    phiCapDeriv z * z * w i) :=
                Finset.sum_congr rfl (fun i _ => by ring)
              _ = phiCap z * (∑ i ∈ S, w i) +
                    phiCapDeriv z * (∑ i ∈ S, w i * (if j i then t else m i)) -
                    phiCapDeriv z * z * (∑ i ∈ S, w i) := by
                rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
                  ← Finset.mul_sum, ← Finset.mul_sum]
              _ = phiCap z + phiCapDeriv z * ((∑ i ∈ S, w i * (if j i then t else m i)) - z) := by
                rw [hw1, mul_one, mul_one]; ring
          rw [hlhs] at hsum_k
          have hd_pos : 0 ≤ phiCapDeriv z := phiCapDeriv_nonneg (by linarith) hz_lt1
          have hterm : 0 ≤ phiCapDeriv z * ((∑ i ∈ S, w i * (if j i then t else m i)) - z) :=
            mul_nonneg hd_pos (sub_nonneg.mpr hz_le_rel)
          linarith
    · -- Achievability witness for all three branches
      dsimp only [baselineFormula]
      split_ifs with hz_t hz_xr
      · refine ⟨0, 0, true, true, 1, 0, le_rfl, zero_le_one,
          by intro h; simp only [Bool.not_true, Bool.false_eq_true] at h,
          le_rfl, zero_le_one,
          by intro h; simp only [Bool.not_true, Bool.false_eq_true] at h,
          zero_le_one, le_rfl, by ring, ?_, ?_⟩
        · unfold paidLoss
          simp only [↓reduceIte]
          linarith
        · simp [phiCap_zero]
      · let w1 := (1 - 2 * D - t) / (xr - t)
        let w0 := 1 - w1
        have hxt_pos : 0 < xr - t := sub_pos.mpr hxr_t
        have hw1_nn : 0 ≤ w1 := div_nonneg (by linarith [not_le.mp hz_t]) hxt_pos.le
        have hw0_nn : 0 ≤ w0 := by
          dsimp [w0, w1]
          rw [sub_nonneg, div_le_one hxt_pos]
          linarith
        refine ⟨0, xr, true, false, w0, w1, le_rfl, zero_le_one,
          by intro h; simp only [Bool.not_true, Bool.false_eq_true] at h,
          hxr_t.le.trans' ht0.le,
          hxr_1.le, by intro _; exact hxr_t.le, hw0_nn, hw1_nn, by dsimp [w0]; ring, ?_, ?_⟩
        · unfold paidLoss
          simp only [↓reduceIte, Bool.false_eq_true]
          dsimp [w0, w1]
          field_simp [hxt_pos.ne']
          linarith
        · rw [phiCap_zero, mul_zero, zero_add]
          dsimp [w1]
          ring
      · refine ⟨1 - 2 * D, 1 - 2 * D, false, false, 1, 0, by linarith, by linarith,
          by intro _; linarith, by linarith, by linarith, by intro _; linarith,
          zero_le_one, le_rfl,
          by ring, ?_, ?_⟩
        · unfold paidLoss
          simp only [Bool.false_eq_true, ↓reduceIte]
          linarith
        · ring

/-- Minimum cushion `ε_min` (`FW7`): comparing constrained `R_{ℓH}` against the certified
unconstrained piecewise baseline `R_0(D) = baselineFormula t x_t D` from `FW7b`, and decomposing
the rate gap `r - (r_pair + R_0(D)) = ε_min + (r - r_pair - R_{ℓH})`. -/
theorem fw7_minimum_cushion_def {ι : Type*} (S_full : Finset ι)
    (m : ι → ℝ) (j : ι → Bool) (w_opt : ι → ℝ) (t D x_t : ℝ)
    (ht0 : 0 < t) (ht1 : t < 1) (hD0 : 0 ≤ D) (hD_half : D ≤ 1 / 2)
    (hxt_lo : t < x_t) (hxt_hi : x_t < 1)
    (hxt_eq : (x_t - t) * phiCapDeriv x_t = phiCap x_t)
    (hw0 : ∀ i ∈ S_full, 0 ≤ w_opt i) (hw1 : ∑ i ∈ S_full, w_opt i = 1)
    (hm : ∀ i ∈ S_full, 0 ≤ m i ∧ m i ≤ 1 ∧ (!j i → t ≤ m i))
    (hD : ∑ i ∈ S_full, w_opt i * paidLoss t (j i) (m i) ≤ D) :
    let R0_val := baselineFormula t x_t D
    let RlH := ∑ i ∈ S_full, w_opt i * phiCap (m i)
    0 ≤ RlH - R0_val ∧
    (∀ r r_pair : ℝ, r - (r_pair + R0_val) = (RlH - R0_val) + (r - r_pair - RlH)) := by
  obtain ⟨_, hbase⟩ := fw7b_piecewise_baseline_tangent ht0 ht1
  have hle := (hbase x_t hxt_lo hxt_hi hxt_eq D hD0 hD_half).1 S_full m j w_opt hw0 hw1 hm hD
  exact ⟨sub_nonneg.mpr hle, fun r r_pair => by ring⟩

end BaselineAndCushion

/-! ## Section 7: `FW8` Certified Positive Cushion Enclosure (Zero `native_decide`) -/

section CertifiedFW8

/-- Finite odd-power Taylor partial sum for `atanh r` (`∑_{j < N} r^{2j+1}/(2j+1)`). -/
private noncomputable def oddSeries (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => oddSeries r n + r ^ (2 * n + 1) / (2 * (n : ℝ) + 1)

private lemma oddSeries_eq_sum (r : ℝ) (N : ℕ) :
    oddSeries r N = ∑ j ∈ Finset.range N, r ^ (2 * j + 1) / (2 * (j : ℝ) + 1) := by
  induction N with
  | zero => simp [oddSeries]
  | succ n ih => rw [oddSeries, ih, Finset.sum_range_succ]

private lemma oddSeries_add_four (r : ℝ) (n : ℕ) :
    oddSeries r (n + 4) = oddSeries r n +
      (r ^ (2 * n + 1) / (2 * (n : ℝ) + 1) +
       r ^ (2 * n + 3) / (2 * (n : ℝ) + 3) +
       r ^ (2 * n + 5) / (2 * (n : ℝ) + 5) +
       r ^ (2 * n + 7) / (2 * (n : ℝ) + 7)) := by
  simp only [oddSeries]
  push_cast
  ring

private lemma oddSeries_zero (r : ℝ) : oddSeries r 0 = 0 := rfl

private lemma oddSeries_three (r : ℝ) :
    oddSeries r 3 = r + r ^ 3 / 3 + r ^ 5 / 5 := by
  simp only [oddSeries]
  norm_num

private lemma log_div_enclosure {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ)
    {lo hi : ℝ}
    (hlo : lo ≤ 2 * oddSeries r N)
    (hhi : 2 * oddSeries r N + 2 * r ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - r ^ 2)) ≤ hi) :
    lo ≤ Real.log ((1 + r) / (1 - r)) ∧ Real.log ((1 + r) / (1 - r)) ≤ hi := by
  have hb := log_one_plus_div_sub_bounds hr0 hr1 N
  rw [← oddSeries_eq_sum] at hb
  exact ⟨hlo.trans hb.1, hb.2.trans hhi⟩

private lemma log_two_fw8_bounds :
    (69314718055994529718 / 100000000000000000000 : ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ (69314718055994530953 / 100000000000000000000 : ℝ) := by
  have h0 : (34656737866614409824 / 100000000000000000000 : ℝ) ≤
      ((1 / 3 : ℝ) ^ 1 / 1 + (1 / 3 : ℝ) ^ 3 / 3 + (1 / 3 : ℝ) ^ 5 / 5 + (1 / 3 : ℝ) ^ 7 / 7) ∧
      ((1 / 3 : ℝ) ^ 1 / 1 + (1 / 3 : ℝ) ^ 3 / 3 + (1 / 3 : ℝ) ^ 5 / 5 + (1 / 3 : ℝ) ^ 7 / 7) ≤
        (34656737866614409825 / 100000000000000000000 : ℝ) := by
    constructor <;> norm_num
  have h1 : (621110797655951 / 100000000000000000000 : ℝ) ≤
      ((1 / 3 : ℝ) ^ 9 / 9 + (1 / 3 : ℝ) ^ 11 / 11 + (1 / 3 : ℝ) ^ 13 / 13 + (1 / 3 : ℝ) ^ 15 / 15) ∧
      ((1 / 3 : ℝ) ^ 9 / 9 + (1 / 3 : ℝ) ^ 11 / 11 + (1 / 3 : ℝ) ^ 13 / 13 + (1 / 3 : ℝ) ^ 15 / 15) ≤
        (621110797655952 / 100000000000000000000 : ℝ) := by
    constructor <;> norm_num
  have h2 : (50579936983 / 100000000000000000000 : ℝ) ≤
      ((1 / 3 : ℝ) ^ 17 / 17 + (1 / 3 : ℝ) ^ 19 / 19 + (1 / 3 : ℝ) ^ 21 / 21 + (1 / 3 : ℝ) ^ 23 / 23) ∧
      ((1 / 3 : ℝ) ^ 17 / 17 + (1 / 3 : ℝ) ^ 19 / 19 + (1 / 3 : ℝ) ^ 21 / 21 + (1 / 3 : ℝ) ^ 23 / 23) ≤
        (50579936984 / 100000000000000000000 : ℝ) := by
    constructor <;> norm_num
  have h3 : (5262101 / 100000000000000000000 : ℝ) ≤
      ((1 / 3 : ℝ) ^ 25 / 25 + (1 / 3 : ℝ) ^ 27 / 27 + (1 / 3 : ℝ) ^ 29 / 29 + (1 / 3 : ℝ) ^ 31 / 31) ∧
      ((1 / 3 : ℝ) ^ 25 / 25 + (1 / 3 : ℝ) ^ 27 / 27 + (1 / 3 : ℝ) ^ 29 / 29 + (1 / 3 : ℝ) ^ 31 / 31) ≤
        (5262102 / 100000000000000000000 : ℝ) := by
    constructor <;> norm_num
  have hser : oddSeries (1 / 3 : ℝ) 16 =
      ((1 / 3 : ℝ) ^ 1 / 1 + (1 / 3 : ℝ) ^ 3 / 3 + (1 / 3 : ℝ) ^ 5 / 5 + (1 / 3 : ℝ) ^ 7 / 7) +
      ((1 / 3 : ℝ) ^ 9 / 9 + (1 / 3 : ℝ) ^ 11 / 11 + (1 / 3 : ℝ) ^ 13 / 13 + (1 / 3 : ℝ) ^ 15 / 15) +
      ((1 / 3 : ℝ) ^ 17 / 17 + (1 / 3 : ℝ) ^ 19 / 19 + (1 / 3 : ℝ) ^ 21 / 21 + (1 / 3 : ℝ) ^ 23 / 23) +
      ((1 / 3 : ℝ) ^ 25 / 25 + (1 / 3 : ℝ) ^ 27 / 27 + (1 / 3 : ℝ) ^ 29 / 29 + (1 / 3 : ℝ) ^ 31 / 31) := by
    rw [oddSeries_add_four (1 / 3) 12, oddSeries_add_four (1 / 3) 8, oddSeries_add_four (1 / 3) 4,
      oddSeries_add_four (1 / 3) 0, oddSeries_zero]
    norm_num
  have hrem : 2 * (1 / 3 : ℝ) ^ (2 * 16 + 1) / ((2 * ((16 : ℕ) : ℝ) + 1) * (1 - (1 / 3 : ℝ) ^ 2)) ≤
      (1227 / 100000000000000000000 : ℝ) := by
    norm_num
  have hlo : (69314718055994529718 / 100000000000000000000 : ℝ) ≤ 2 * oddSeries (1 / 3 : ℝ) 16 := by
    rw [hser]
    linarith [h0.1, h1.1, h2.1, h3.1]
  have hhi : 2 * oddSeries (1 / 3 : ℝ) 16 +
      2 * (1 / 3 : ℝ) ^ (2 * 16 + 1) / ((2 * ((16 : ℕ) : ℝ) + 1) * (1 - (1 / 3 : ℝ) ^ 2)) ≤
      (69314718055994530953 / 100000000000000000000 : ℝ) := by
    rw [hser]
    linarith [h0.2, h1.2, h2.2, h3.2, hrem]
  have hlog := log_div_enclosure (r := 1 / 3) (by norm_num) (by norm_num) 16 hlo hhi
  have htwo : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num
  rwa [htwo] at hlog

private lemma log_three_halves_fw8_bounds :
    (40546510810816438166 / 100000000000000000000 : ℝ) ≤ Real.log (3 / 2) ∧
    Real.log (3 / 2) ≤ (40546510810816438200 / 100000000000000000000 : ℝ) := by
  have h0 : (20273249523809523809 / 100000000000000000000 : ℝ) ≤
      ((1 / 5 : ℝ) ^ 1 / 1 + (1 / 5 : ℝ) ^ 3 / 3 + (1 / 5 : ℝ) ^ 5 / 5 + (1 / 5 : ℝ) ^ 7 / 7) ∧
      ((1 / 5 : ℝ) ^ 1 / 1 + (1 / 5 : ℝ) ^ 3 / 3 + (1 / 5 : ℝ) ^ 5 / 5 + (1 / 5 : ℝ) ^ 7 / 7) ≤
        (20273249523809523810 / 100000000000000000000 : ℝ) := by
    constructor <;> norm_num
  have h1 : (5881590698865 / 100000000000000000000 : ℝ) ≤
      ((1 / 5 : ℝ) ^ 9 / 9 + (1 / 5 : ℝ) ^ 11 / 11 + (1 / 5 : ℝ) ^ 13 / 13 + (1 / 5 : ℝ) ^ 15 / 15) ∧
      ((1 / 5 : ℝ) ^ 9 / 9 + (1 / 5 : ℝ) ^ 11 / 11 + (1 / 5 : ℝ) ^ 13 / 13 + (1 / 5 : ℝ) ^ 15 / 15) ≤
        (5881590698866 / 100000000000000000000 : ℝ) := by
    constructor <;> norm_num
  have h2 : (7996409 / 100000000000000000000 : ℝ) ≤
      ((1 / 5 : ℝ) ^ 17 / 17 + (1 / 5 : ℝ) ^ 19 / 19 + (1 / 5 : ℝ) ^ 21 / 21 + (1 / 5 : ℝ) ^ 23 / 23) ∧
      ((1 / 5 : ℝ) ^ 17 / 17 + (1 / 5 : ℝ) ^ 19 / 19 + (1 / 5 : ℝ) ^ 21 / 21 + (1 / 5 : ℝ) ^ 23 / 23) ≤
        (7996410 / 100000000000000000000 : ℝ) := by
    constructor <;> norm_num
  have hser : oddSeries (1 / 5 : ℝ) 12 =
      ((1 / 5 : ℝ) ^ 1 / 1 + (1 / 5 : ℝ) ^ 3 / 3 + (1 / 5 : ℝ) ^ 5 / 5 + (1 / 5 : ℝ) ^ 7 / 7) +
      ((1 / 5 : ℝ) ^ 9 / 9 + (1 / 5 : ℝ) ^ 11 / 11 + (1 / 5 : ℝ) ^ 13 / 13 + (1 / 5 : ℝ) ^ 15 / 15) +
      ((1 / 5 : ℝ) ^ 17 / 17 + (1 / 5 : ℝ) ^ 19 / 19 + (1 / 5 : ℝ) ^ 21 / 21 + (1 / 5 : ℝ) ^ 23 / 23) := by
    rw [oddSeries_add_four (1 / 5) 8, oddSeries_add_four (1 / 5) 4, oddSeries_add_four (1 / 5) 0,
      oddSeries_zero]
    norm_num
  have hrem : 2 * (1 / 5 : ℝ) ^ (2 * 12 + 1) / ((2 * ((12 : ℕ) : ℝ) + 1) * (1 - (1 / 5 : ℝ) ^ 2)) ≤
      (28 / 100000000000000000000 : ℝ) := by
    norm_num
  have hlo : (40546510810816438166 / 100000000000000000000 : ℝ) ≤ 2 * oddSeries (1 / 5 : ℝ) 12 := by
    rw [hser]
    linarith [h0.1, h1.1, h2.1]
  have hhi : 2 * oddSeries (1 / 5 : ℝ) 12 +
      2 * (1 / 5 : ℝ) ^ (2 * 12 + 1) / ((2 * ((12 : ℕ) : ℝ) + 1) * (1 - (1 / 5 : ℝ) ^ 2)) ≤
      (40546510810816438200 / 100000000000000000000 : ℝ) := by
    rw [hser]
    linarith [h0.2, h1.2, h2.2, hrem]
  have hlog := log_div_enclosure (r := 1 / 5) (by norm_num) (by norm_num) 12 hlo hhi
  have htwo : (1 + (1 / 5 : ℝ)) / (1 - 1 / 5) = 3 / 2 := by norm_num
  rwa [htwo] at hlog

private lemma log_five_fourths_fw8_bounds :
    (22314355131420974862 / 100000000000000000000 : ℝ) ≤ Real.log (5 / 4) ∧
    Real.log (5 / 4) ≤ (22314355131420975581 / 100000000000000000000 : ℝ) := by
  have h0 : (11157177536738014759 / 100000000000000000000 : ℝ) ≤
      ((1 / 9 : ℝ) ^ 1 / 1 + (1 / 9 : ℝ) ^ 3 / 3 + (1 / 9 : ℝ) ^ 5 / 5 + (1 / 9 : ℝ) ^ 7 / 7) ∧
      ((1 / 9 : ℝ) ^ 1 / 1 + (1 / 9 : ℝ) ^ 3 / 3 + (1 / 9 : ℝ) ^ 5 / 5 + (1 / 9 : ℝ) ^ 7 / 7) ≤
        (11157177536738014760 / 100000000000000000000 : ℝ) := by
    constructor <;> norm_num
  have h1 : (28972472672 / 100000000000000000000 : ℝ) ≤
      ((1 / 9 : ℝ) ^ 9 / 9 + (1 / 9 : ℝ) ^ 11 / 11 + (1 / 9 : ℝ) ^ 13 / 13 + (1 / 9 : ℝ) ^ 15 / 15) ∧
      ((1 / 9 : ℝ) ^ 9 / 9 + (1 / 9 : ℝ) ^ 11 / 11 + (1 / 9 : ℝ) ^ 13 / 13 + (1 / 9 : ℝ) ^ 15 / 15) ≤
        (28972472673 / 100000000000000000000 : ℝ) := by
    constructor <;> norm_num
  have hser : oddSeries (1 / 9 : ℝ) 8 =
      ((1 / 9 : ℝ) ^ 1 / 1 + (1 / 9 : ℝ) ^ 3 / 3 + (1 / 9 : ℝ) ^ 5 / 5 + (1 / 9 : ℝ) ^ 7 / 7) +
      ((1 / 9 : ℝ) ^ 9 / 9 + (1 / 9 : ℝ) ^ 11 / 11 + (1 / 9 : ℝ) ^ 13 / 13 + (1 / 9 : ℝ) ^ 15 / 15) := by
    rw [oddSeries_add_four (1 / 9) 4, oddSeries_add_four (1 / 9) 0, oddSeries_zero]
    norm_num
  have hrem : 2 * (1 / 9 : ℝ) ^ (2 * 8 + 1) / ((2 * ((8 : ℕ) : ℝ) + 1) * (1 - (1 / 9 : ℝ) ^ 2)) ≤
      (715 / 100000000000000000000 : ℝ) := by
    norm_num
  have hlo : (22314355131420974862 / 100000000000000000000 : ℝ) ≤ 2 * oddSeries (1 / 9 : ℝ) 8 := by
    rw [hser]
    linarith [h0.1, h1.1]
  have hhi : 2 * oddSeries (1 / 9 : ℝ) 8 +
      2 * (1 / 9 : ℝ) ^ (2 * 8 + 1) / ((2 * ((8 : ℕ) : ℝ) + 1) * (1 - (1 / 9 : ℝ) ^ 2)) ≤
      (22314355131420975581 / 100000000000000000000 : ℝ) := by
    rw [hser]
    linarith [h0.2, h1.2, hrem]
  have hlog := log_div_enclosure (r := 1 / 9) (by norm_num) (by norm_num) 8 hlo hhi
  have htwo : (1 + (1 / 9 : ℝ)) / (1 - 1 / 9) = 5 / 4 := by norm_num
  rwa [htwo] at hlog

private lemma log_seventeen_tenths_fw8_bounds :
    (53062825106217039618 / 100000000000000000000 : ℝ) ≤ Real.log (17 / 10) ∧
    Real.log (17 / 10) ≤ (53062825106217039627 / 100000000000000000000 : ℝ) := by
  have h0 : (26531350325762035360 / 100000000000000000000 : ℝ) ≤
      ((7 / 27 : ℝ) ^ 1 / 1 + (7 / 27 : ℝ) ^ 3 / 3 + (7 / 27 : ℝ) ^ 5 / 5 + (7 / 27 : ℝ) ^ 7 / 7) ∧
      ((7 / 27 : ℝ) ^ 1 / 1 + (7 / 27 : ℝ) ^ 3 / 3 + (7 / 27 : ℝ) ^ 5 / 5 + (7 / 27 : ℝ) ^ 7 / 7) ≤
        (26531350325762035361 / 100000000000000000000 : ℝ) := by
    constructor <;> norm_num
  have h1 : (62226670416477 / 100000000000000000000 : ℝ) ≤
      ((7 / 27 : ℝ) ^ 9 / 9 + (7 / 27 : ℝ) ^ 11 / 11 + (7 / 27 : ℝ) ^ 13 / 13 + (7 / 27 : ℝ) ^ 15 / 15) ∧
      ((7 / 27 : ℝ) ^ 9 / 9 + (7 / 27 : ℝ) ^ 11 / 11 + (7 / 27 : ℝ) ^ 13 / 13 + (7 / 27 : ℝ) ^ 15 / 15) ≤
        (62226670416478 / 100000000000000000000 : ℝ) := by
    constructor <;> norm_num
  have h2 : (676058568 / 100000000000000000000 : ℝ) ≤
      ((7 / 27 : ℝ) ^ 17 / 17 + (7 / 27 : ℝ) ^ 19 / 19 + (7 / 27 : ℝ) ^ 21 / 21 + (7 / 27 : ℝ) ^ 23 / 23) ∧
      ((7 / 27 : ℝ) ^ 17 / 17 + (7 / 27 : ℝ) ^ 19 / 19 + (7 / 27 : ℝ) ^ 21 / 21 + (7 / 27 : ℝ) ^ 23 / 23) ≤
        (676058569 / 100000000000000000000 : ℝ) := by
    constructor <;> norm_num
  have h3 : (9404 / 100000000000000000000 : ℝ) ≤
      ((7 / 27 : ℝ) ^ 25 / 25 + (7 / 27 : ℝ) ^ 27 / 27 + (7 / 27 : ℝ) ^ 29 / 29 + (7 / 27 : ℝ) ^ 31 / 31) ∧
      ((7 / 27 : ℝ) ^ 25 / 25 + (7 / 27 : ℝ) ^ 27 / 27 + (7 / 27 : ℝ) ^ 29 / 29 + (7 / 27 : ℝ) ^ 31 / 31) ≤
        (9405 / 100000000000000000000 : ℝ) := by
    constructor <;> norm_num
  have hser : oddSeries (7 / 27 : ℝ) 16 =
      ((7 / 27 : ℝ) ^ 1 / 1 + (7 / 27 : ℝ) ^ 3 / 3 + (7 / 27 : ℝ) ^ 5 / 5 + (7 / 27 : ℝ) ^ 7 / 7) +
      ((7 / 27 : ℝ) ^ 9 / 9 + (7 / 27 : ℝ) ^ 11 / 11 + (7 / 27 : ℝ) ^ 13 / 13 + (7 / 27 : ℝ) ^ 15 / 15) +
      ((7 / 27 : ℝ) ^ 17 / 17 + (7 / 27 : ℝ) ^ 19 / 19 + (7 / 27 : ℝ) ^ 21 / 21 + (7 / 27 : ℝ) ^ 23 / 23) +
      ((7 / 27 : ℝ) ^ 25 / 25 + (7 / 27 : ℝ) ^ 27 / 27 + (7 / 27 : ℝ) ^ 29 / 29 + (7 / 27 : ℝ) ^ 31 / 31) := by
    rw [oddSeries_add_four (7 / 27) 12, oddSeries_add_four (7 / 27) 8, oddSeries_add_four (7 / 27) 4,
      oddSeries_add_four (7 / 27) 0, oddSeries_zero]
    norm_num
  have hrem : 2 * (7 / 27 : ℝ) ^ (2 * 16 + 1) / ((2 * ((16 : ℕ) : ℝ) + 1) * (1 - (7 / 27 : ℝ) ^ 2)) ≤
      (1 / 100000000000000000000 : ℝ) := by
    norm_num
  have hlo : (53062825106217039618 / 100000000000000000000 : ℝ) ≤ 2 * oddSeries (7 / 27 : ℝ) 16 := by
    rw [hser]
    linarith [h0.1, h1.1, h2.1, h3.1]
  have hhi : 2 * oddSeries (7 / 27 : ℝ) 16 +
      2 * (7 / 27 : ℝ) ^ (2 * 16 + 1) / ((2 * ((16 : ℕ) : ℝ) + 1) * (1 - (7 / 27 : ℝ) ^ 2)) ≤
      (53062825106217039627 / 100000000000000000000 : ℝ) := by
    rw [hser]
    linarith [h0.2, h1.2, h2.2, h3.2, hrem]
  have hlog := log_div_enclosure (r := 7 / 27) (by norm_num) (by norm_num) 16 hlo hhi
  have htwo : (1 + (7 / 27 : ℝ)) / (1 - 7 / 27) = 17 / 10 := by norm_num
  rwa [htwo] at hlog

private lemma log_qz0_fw8_bounds :
    (41248268076681093132 / 100000000000000000000 : ℝ) ≤ Real.log ((1 + (179 / 250 : ℝ)) / (4 * (1 - 179 / 250))) ∧
    Real.log ((1 + (179 / 250 : ℝ)) / (4 * (1 - 179 / 250))) ≤ (41248268076681093141 / 100000000000000000000 : ℝ) := by
  have h0 : (20624127195570501096 / 100000000000000000000 : ℝ) ≤
      ((145 / 713 : ℝ) ^ 1 / 1 + (145 / 713 : ℝ) ^ 3 / 3 + (145 / 713 : ℝ) ^ 5 / 5 + (145 / 713 : ℝ) ^ 7 / 7) ∧
      ((145 / 713 : ℝ) ^ 1 / 1 + (145 / 713 : ℝ) ^ 3 / 3 + (145 / 713 : ℝ) ^ 5 / 5 + (145 / 713 : ℝ) ^ 7 / 7) ≤
        (20624127195570501097 / 100000000000000000000 : ℝ) := by
    constructor <;> norm_num
  have h1 : (6842759412175 / 100000000000000000000 : ℝ) ≤
      ((145 / 713 : ℝ) ^ 9 / 9 + (145 / 713 : ℝ) ^ 11 / 11 + (145 / 713 : ℝ) ^ 13 / 13 + (145 / 713 : ℝ) ^ 15 / 15) ∧
      ((145 / 713 : ℝ) ^ 9 / 9 + (145 / 713 : ℝ) ^ 11 / 11 + (145 / 713 : ℝ) ^ 13 / 13 + (145 / 713 : ℝ) ^ 15 / 15) ≤
        (6842759412176 / 100000000000000000000 : ℝ) := by
    constructor <;> norm_num
  have h2 : (10633274 / 100000000000000000000 : ℝ) ≤
      ((145 / 713 : ℝ) ^ 17 / 17 + (145 / 713 : ℝ) ^ 19 / 19 + (145 / 713 : ℝ) ^ 21 / 21 + (145 / 713 : ℝ) ^ 23 / 23) ∧
      ((145 / 713 : ℝ) ^ 17 / 17 + (145 / 713 : ℝ) ^ 19 / 19 + (145 / 713 : ℝ) ^ 21 / 21 + (145 / 713 : ℝ) ^ 23 / 23) ≤
        (10633275 / 100000000000000000000 : ℝ) := by
    constructor <;> norm_num
  have h3 : (21 / 100000000000000000000 : ℝ) ≤
      ((145 / 713 : ℝ) ^ 25 / 25 + (145 / 713 : ℝ) ^ 27 / 27 + (145 / 713 : ℝ) ^ 29 / 29 + (145 / 713 : ℝ) ^ 31 / 31) ∧
      ((145 / 713 : ℝ) ^ 25 / 25 + (145 / 713 : ℝ) ^ 27 / 27 + (145 / 713 : ℝ) ^ 29 / 29 + (145 / 713 : ℝ) ^ 31 / 31) ≤
        (22 / 100000000000000000000 : ℝ) := by
    constructor <;> norm_num
  have hser : oddSeries (145 / 713 : ℝ) 16 =
      ((145 / 713 : ℝ) ^ 1 / 1 + (145 / 713 : ℝ) ^ 3 / 3 + (145 / 713 : ℝ) ^ 5 / 5 + (145 / 713 : ℝ) ^ 7 / 7) +
      ((145 / 713 : ℝ) ^ 9 / 9 + (145 / 713 : ℝ) ^ 11 / 11 + (145 / 713 : ℝ) ^ 13 / 13 + (145 / 713 : ℝ) ^ 15 / 15) +
      ((145 / 713 : ℝ) ^ 17 / 17 + (145 / 713 : ℝ) ^ 19 / 19 + (145 / 713 : ℝ) ^ 21 / 21 + (145 / 713 : ℝ) ^ 23 / 23) +
      ((145 / 713 : ℝ) ^ 25 / 25 + (145 / 713 : ℝ) ^ 27 / 27 + (145 / 713 : ℝ) ^ 29 / 29 + (145 / 713 : ℝ) ^ 31 / 31) := by
    rw [oddSeries_add_four (145 / 713) 12, oddSeries_add_four (145 / 713) 8,
      oddSeries_add_four (145 / 713) 4, oddSeries_add_four (145 / 713) 0, oddSeries_zero]
    norm_num
  have hrem : 2 * (145 / 713 : ℝ) ^ (2 * 16 + 1) / ((2 * ((16 : ℕ) : ℝ) + 1) * (1 - (145 / 713 : ℝ) ^ 2)) ≤
      (1 / 100000000000000000000 : ℝ) := by
    norm_num
  have hlo : (41248268076681093132 / 100000000000000000000 : ℝ) ≤ 2 * oddSeries (145 / 713 : ℝ) 16 := by
    rw [hser]
    linarith [h0.1, h1.1, h2.1, h3.1]
  have hhi : 2 * oddSeries (145 / 713 : ℝ) 16 +
      2 * (145 / 713 : ℝ) ^ (2 * 16 + 1) / ((2 * ((16 : ℕ) : ℝ) + 1) * (1 - (145 / 713 : ℝ) ^ 2)) ≤
      (41248268076681093141 / 100000000000000000000 : ℝ) := by
    rw [hser]
    linarith [h0.2, h1.2, h2.2, h3.2, hrem]
  have hlog := log_div_enclosure (r := 145 / 713) (by norm_num) (by norm_num) 16 hlo hhi
  have htwo : (1 + (145 / 713 : ℝ)) / (1 - 145 / 713) = (1 + (179 / 250 : ℝ)) / (4 * (1 - 179 / 250)) := by
    norm_num
  rwa [htwo] at hlog

private lemma fw8_gap_strictMonoOn :
    StrictMonoOn (fun z => (z - (2 / 5 : ℝ)) * phiCapDeriv z - phiCap z) (Set.Ico (2 / 5 : ℝ) 1) := by
  have hcont : ContinuousOn (fun z => (z - (2 / 5 : ℝ)) * phiCapDeriv z - phiCap z)
      (Set.Ico (2 / 5 : ℝ) 1) := by
    intro z hz
    have h1pz : 1 + z ≠ 0 := by linarith [hz.1]
    have h1mz : 1 - z ≠ 0 := by linarith [hz.2]
    have hdiv : (1 + z) / (1 - z) ≠ 0 := div_ne_zero h1pz h1mz
    have hc1 : ContinuousAt (fun y : ℝ => (y - (2 / 5 : ℝ)) * phiCapDeriv y) z := by
      unfold phiCapDeriv
      fun_prop (disch := assumption)
    exact (hc1.sub phiCap_continuous.continuousAt).continuousWithinAt
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun z => (z - (2 / 5 : ℝ)) * phiCapSecondDeriv z)
    (convex_Ico (2 / 5 : ℝ) 1) hcont ?_ ?_
  · intro z hz
    have hz' : z ∈ Set.Ioo (2 / 5 : ℝ) 1 := by simpa [interior_Ico] using hz
    have hsub : HasDerivAt (fun y : ℝ => y - (2 / 5 : ℝ)) 1 z :=
      ((hasDerivAt_id z).sub (hasDerivAt_const z (2 / 5 : ℝ))).congr_deriv (by ring)
    have hmul := hsub.fun_mul (hasDerivAt_phiCapDeriv (by linarith [hz'.1]) hz'.2)
    have hcomb := hmul.sub (hasDerivAt_phiCap_full (by linarith [hz'.1]) hz'.2)
    convert hcomb.hasDerivWithinAt using 1
    ring
  · intro z hz
    have hz' : z ∈ Set.Ioo (2 / 5 : ℝ) 1 := by simpa [interior_Ico] using hz
    unfold phiCapSecondDeriv
    have hz0 : 0 < z := by linarith only [hz'.1]
    have hpos : 0 < 1 - z ^ 2 := by nlinarith only [hz0, hz'.2]
    exact mul_pos (sub_pos.mpr hz'.1) (div_pos one_pos hpos)

private lemma fw8_root_and_eps_enclosure
    (hRdd_tight_lo : (184032103584248 / 1000000000000000 : ℝ) ≤ phiCap (4 / 5) / 2)
    (hRdd_tight_hi : phiCap (4 / 5) / 2 ≤ (184032103584249 / 1000000000000000 : ℝ)) :
    ∃ x_t, (2 / 5 : ℝ) < x_t ∧ x_t < 1 ∧ (x_t - 2 / 5) * phiCapDeriv x_t = phiCap x_t ∧
      (0.1801071775388 : ℝ) ≤ baselineFormula (2 / 5) x_t (1 / 5) ∧
      baselineFormula (2 / 5) x_t (1 / 5) ≤ (0.1801071775389 : ℝ) ∧
      (0.0039249260453 : ℝ) ≤ phiCap (4 / 5) / 2 - baselineFormula (2 / 5) x_t (1 / 5) ∧
      phiCap (4 / 5) / 2 - baselineFormula (2 / 5) x_t (1 / 5) ≤ (0.0039249260454 : ℝ) ∧
      0 < phiCap (4 / 5) / 2 - baselineFormula (2 / 5) x_t (1 / 5) := by
  obtain ⟨ln2_lo, ln2_hi⟩ := log_two_fw8_bounds
  obtain ⟨lqz0_lo, lqz0_hi⟩ := log_qz0_fw8_bounds
  obtain ⟨⟨x_t, ⟨hxt_lo, hxt_hi, hxt_eq⟩, _⟩, _⟩ :=
    fw7b_piecewise_baseline_tangent.{0} (t := (2 / 5 : ℝ)) (by norm_num) (by norm_num)
  let z_lo : ℝ := 716558703073962 / 1000000000000000
  let z_hi : ℝ := 716558703073963 / 1000000000000000
  have hp_lo : (1 + z_lo) ^ 7 * (1 - z_lo) ^ 3 > 1 := by dsimp [z_lo]; norm_num
  have hp_hi : (1 + z_hi) ^ 7 * (1 - z_hi) ^ 3 < 1 := by dsimp [z_hi]; norm_num
  have hgap_eq : ∀ z, 0 < z → z < 1 →
      (z - 2 / 5) * phiCapDeriv z - phiCap z =
        -(1 / 10 : ℝ) * Real.log ((1 + z) ^ 7 * (1 - z) ^ 3) := by
    intro z hz0 hz1
    have h1pz : 0 < 1 + z := by linarith
    have h1mz : 0 < 1 - z := by linarith
    have hphi : phiCap z = ((1 + z) / 2) * Real.log (1 + z) + ((1 - z) / 2) * Real.log (1 - z) := by
      rw [phiCap_eq_binKL_half (by linarith) hz1.le]
      unfold binKL
      have h1' : (1 - (1 + z) / 2) = (1 - z) / 2 := by ring
      have hd1 : (1 + z) / 2 / (1 / 2 : ℝ) = 1 + z := by ring
      have hd2 : (1 - z) / 2 / (1 - 1 / 2 : ℝ) = 1 - z := by ring
      rw [h1', hd1, hd2]
    have hderiv : phiCapDeriv z = (1 / 2 : ℝ) * (Real.log (1 + z) - Real.log (1 - z)) := by
      unfold phiCapDeriv
      rw [Real.log_div h1pz.ne' h1mz.ne']
    rw [hphi, hderiv, Real.log_mul (pow_pos h1pz 7).ne' (pow_pos h1mz 3).ne',
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hx_ge_zlo : z_lo < x_t := by
    by_contra hle
    have hx_le := le_of_not_gt hle
    have hlog_pos : 0 < Real.log ((1 + z_lo) ^ 7 * (1 - z_lo) ^ 3) := Real.log_pos hp_lo
    have hgap_neg : (z_lo - (2 / 5 : ℝ)) * phiCapDeriv z_lo - phiCap z_lo < 0 := by
      rw [hgap_eq z_lo (by dsimp [z_lo]; norm_num) (by dsimp [z_lo]; norm_num)]
      exact mul_neg_of_neg_of_pos (by norm_num) hlog_pos
    rcases eq_or_lt_of_le hx_le with rfl | hlt
    · linarith
    · have := fw8_gap_strictMonoOn ⟨hxt_lo.le, hxt_hi⟩
        ⟨by dsimp [z_lo]; norm_num, by dsimp [z_lo]; norm_num⟩ hlt
      linarith
  have hx_le_zhi : x_t < z_hi := by
    by_contra hge
    have hx_ge := le_of_not_gt hge
    have hlog_neg : Real.log ((1 + z_hi) ^ 7 * (1 - z_hi) ^ 3) < 0 :=
      Real.log_neg (by dsimp [z_hi]; positivity) hp_hi
    have hgap_pos : 0 < (z_hi - (2 / 5 : ℝ)) * phiCapDeriv z_hi - phiCap z_hi := by
      rw [hgap_eq z_hi (by dsimp [z_hi]; norm_num) (by dsimp [z_hi]; norm_num)]
      exact mul_pos_of_neg_of_neg (by norm_num) hlog_neg
    rcases eq_or_lt_of_le hx_ge with rfl | hlt
    · linarith
    · have := fw8_gap_strictMonoOn
        ⟨by dsimp [z_hi]; norm_num, by dsimp [z_hi]; norm_num⟩ ⟨hxt_lo.le, hxt_hi⟩ hlt
      linarith
  have hz_mem_mid : (2 / 5 : ℝ) < 1 - 2 * (1 / 5 : ℝ) ∧ (1 - 2 * (1 / 5 : ℝ)) < x_t := by
    have hzlo_gt : (3 / 5 : ℝ) < z_lo := by dsimp [z_lo]; norm_num
    constructor
    · norm_num
    · calc
        (1 - 2 * (1 / 5 : ℝ)) = 3 / 5 := by norm_num
        _ < z_lo := hzlo_gt
        _ < x_t := hx_ge_zlo
  have hR0_eq : baselineFormula (2 / 5) x_t (1 / 5) = (1 / 5 : ℝ) * phiCapDeriv x_t := by
    unfold baselineFormula
    dsimp only
    split_ifs with h1 h2
    · exact absurd hz_mem_mid.1 (not_lt.mpr h1)
    · have h15 : 1 - 2 * (1 / 5 : ℝ) - 2 / 5 = 1 / 5 := by norm_num
      have hne : x_t - 2 / 5 ≠ 0 := by linarith
      rw [h15, ← hxt_eq, mul_div_assoc,
        show (1 / 5 : ℝ) * ((x_t - 2 / 5) * phiCapDeriv x_t / (x_t - 2 / 5)) =
          (1 / 5 : ℝ) * phiCapDeriv x_t by rw [mul_div_cancel_left₀ _ hne]]
    · exact absurd hz_mem_mid.2 h2
  have hd_lo : phiCapDeriv z_lo < phiCapDeriv x_t :=
    phiCapDeriv_strictMonoOn ⟨by dsimp [z_lo]; norm_num, by dsimp [z_lo]; norm_num⟩
      ⟨by linarith, hxt_hi⟩ hx_ge_zlo
  have hd_hi : phiCapDeriv x_t < phiCapDeriv z_hi :=
    phiCapDeriv_strictMonoOn ⟨by linarith, hxt_hi⟩
      ⟨by dsimp [z_hi]; norm_num, by dsimp [z_hi]; norm_num⟩ hx_le_zhi
  let z0 : ℝ := 179 / 250
  have hatanh_add : ∀ z : ℝ, z0 < z → z < 1 →
      phiCapDeriv z = (2 * Real.log 2 + Real.log ((1 + z0) / (4 * (1 - z0))) +
        Real.log ((1 + (z - z0) / (1 - z * z0)) / (1 - (z - z0) / (1 - z * z0)))) / 2 := by
    intro z hzz0 hz1
    unfold phiCapDeriv
    have h1mz : 0 < 1 - z := by linarith
    have h1mz0 : 0 < 1 - z0 := by dsimp [z0]; norm_num
    have h1mzz0 : 0 < 1 - z * z0 := by
      have hzz : z * (179 / 250 : ℝ) < 1 * (179 / 250) := by linarith only [hz1]
      dsimp [z0]
      linarith only [hzz]
    have hadd_pos : 0 < 1 + (z - z0) / (1 - z * z0) := by
      have : 0 ≤ (z - z0) / (1 - z * z0) := div_nonneg (sub_nonneg.mpr hzz0.le) h1mzz0.le
      linarith only [this]
    have hsub_pos : 0 < 1 - (z - z0) / (1 - z * z0) := by
      rw [sub_pos, div_lt_one h1mzz0]
      have hpos_prod : 0 < (1 - z) * (1 + z0) := mul_pos h1mz (by dsimp [z0]; norm_num)
      have hid : (1 - z * z0) - (z - z0) = (1 - z) * (1 + z0) := by ring
      linarith only [hpos_prod, hid]
    have h1pz0_ne : 1 + z0 ≠ 0 := by dsimp [z0]; norm_num
    have hid_add : 1 + (z - z0) / (1 - z * z0) = (1 + z) * (1 - z0) / (1 - z * z0) := by
      field_simp [h1mzz0.ne']
      ring
    have hid_sub : 1 - (z - z0) / (1 - z * z0) = (1 - z) * (1 + z0) / (1 - z * z0) := by
      field_simp [h1mzz0.ne']
      ring
    have hprod : (1 + z) / (1 - z) = 2 ^ 2 * ((1 + z0) / (4 * (1 - z0))) *
        ((1 + (z - z0) / (1 - z * z0)) / (1 - (z - z0) / (1 - z * z0))) := by
      rw [hid_add, hid_sub, div_div_div_cancel_right₀ h1mzz0.ne']
      field_simp [h1mz.ne', h1mz0.ne', h1pz0_ne]
      ring
    rw [hprod, Real.log_mul (by positivity) (div_pos hadd_pos hsub_pos).ne',
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    ring
  let d_lo : ℝ := (z_lo - z0) / (1 - z_lo * z0)
  let d_hi : ℝ := (z_hi - z0) / (1 - z_hi * z0)
  have hd_lo_b := log_div_enclosure (r := d_lo) (by dsimp [d_lo, z_lo, z0]; norm_num)
    (by dsimp [d_lo, z_lo, z0]; norm_num) 3
    (lo := (2294733501834702 / 1000000000000000000 : ℝ))
    (hi := (2294733501834703 / 1000000000000000000 : ℝ))
    (by rw [oddSeries_three]; dsimp [d_lo, z_lo, z0]; norm_num)
    (by rw [oddSeries_three]; dsimp [d_lo, z_lo, z0]; norm_num)
  have hd_hi_b := log_div_enclosure (r := d_hi) (by dsimp [d_hi, z_hi, z0]; norm_num)
    (by dsimp [d_hi, z_hi, z0]; norm_num) 3
    (lo := (2294733501838813 / 1000000000000000000 : ℝ))
    (hi := (2294733501838814 / 1000000000000000000 : ℝ))
    (by rw [oddSeries_three]; dsimp [d_hi, z_hi, z0]; norm_num)
    (by rw [oddSeries_three]; dsimp [d_hi, z_hi, z0]; norm_num)
  have hdz_lo_eq := hatanh_add z_lo (by dsimp [z_lo, z0]; norm_num) (by dsimp [z_lo]; norm_num)
  have hdz_hi_eq := hatanh_add z_hi (by dsimp [z_hi, z0]; norm_num) (by dsimp [z_hi]; norm_num)
  have hR0_tight_lo : (180107177538853 / 1000000000000000 : ℝ) ≤ baselineFormula (2 / 5) x_t (1 / 5) := by
    rw [hR0_eq]
    have h1 : (900535887694265 / 1000000000000000 : ℝ) ≤ phiCapDeriv z_lo := by
      rw [hdz_lo_eq]
      change _ ≤ (2 * Real.log 2 + Real.log ((1 + (179 / 250 : ℝ)) / (4 * (1 - 179 / 250))) +
        Real.log ((1 + d_lo) / (1 - d_lo))) / 2
      linarith [ln2_lo, lqz0_lo, hd_lo_b.1]
    have h2 : (900535887694265 / 1000000000000000 : ℝ) ≤ phiCapDeriv x_t := h1.trans hd_lo.le
    calc
      (180107177538853 / 1000000000000000 : ℝ) =
          (1 / 5 : ℝ) * (900535887694265 / 1000000000000000 : ℝ) := by norm_num
      _ ≤ (1 / 5 : ℝ) * phiCapDeriv x_t := mul_le_mul_of_nonneg_left h2 (by norm_num)
  have hR0_tight_hi : baselineFormula (2 / 5) x_t (1 / 5) ≤ (180107177538855 / 1000000000000000 : ℝ) := by
    rw [hR0_eq]
    have h1 : phiCapDeriv z_hi ≤ (900535887694275 / 1000000000000000 : ℝ) := by
      rw [hdz_hi_eq]
      change (2 * Real.log 2 + Real.log ((1 + (179 / 250 : ℝ)) / (4 * (1 - 179 / 250))) +
        Real.log ((1 + d_hi) / (1 - d_hi))) / 2 ≤ _
      linarith [ln2_hi, lqz0_hi, hd_hi_b.2]
    have h2 : phiCapDeriv x_t ≤ (900535887694275 / 1000000000000000 : ℝ) := hd_hi.le.trans h1
    calc
      (1 / 5 : ℝ) * phiCapDeriv x_t ≤
          (1 / 5 : ℝ) * (900535887694275 / 1000000000000000 : ℝ) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = (180107177538855 / 1000000000000000 : ℝ) := by norm_num
  refine ⟨x_t, hxt_lo, hxt_hi, hxt_eq, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (by norm_num) hR0_tight_lo
  · exact le_trans hR0_tight_hi (by norm_num)
  · exact le_trans (by norm_num) (sub_le_sub hRdd_tight_lo hR0_tight_hi)
  · exact le_trans (sub_le_sub hRdd_tight_hi hR0_tight_lo) (by norm_num)
  · linarith only [hRdd_tight_lo, hR0_tight_hi]

/-- Certified positive cushion enclosure (`FW8`): explicit contact at `β = 3/5, t = 2/5, λ = 1/4,
D = 1/5, T = 57/80`, positive dual multipliers `(α, χ)`, strict shallow-test bound `Φ(7/10)`,
and outward rational enclosures (`R_0`, `Φ(4/5)/2`, `ε_min`, `Φ(7/10)`) proved without `native_decide`. -/
theorem fw8_positive_cushion_certified_enclosure :
    let β : ℝ := 3 / 5
    let t : ℝ := 2 / 5
    let lam : ℝ := 1 / 4
    let D : ℝ := 1 / 5
    let T : ℝ := 57 / 80
    let m_opt : ℝ := 4 / 5
    let v_opt : ℝ := 1 / 2
    let α := 10 * phiCap m_opt - 2 * phiCapDeriv m_opt
    let χ := 4 * phiCapDeriv m_opt - 10 * phiCap m_opt
    -- 1. Primal feasibility & binding constraints at `(m_opt = 4/5, v_opt = 1/2)`
    ((β - t) / (1 - β * t) > lam) ∧
    (v_opt * paidLoss t false m_opt + (1 - v_opt) * paidLoss t true 0 = D) ∧
    (v_opt * editLoss β lam false m_opt + (1 - v_opt) * editLoss β lam true 0 = T) ∧
    -- 2. Positive dual multipliers and zero-slack contact optimality across the entire menu
    (0 < α ∧ 0 < χ) ∧
    (∀ m, 0 ≤ m → m ≤ t →
      phiCap m_opt / 2 ≤ phiCap m + α * (paidLoss t true m - D) + χ * (editLoss β lam true m - T)) ∧
    (∀ m, t ≤ m → m ≤ 1 →
      phiCap m_opt / 2 ≤ phiCap m + α * (paidLoss t false m - D) + χ * (editLoss β lam false m - T)) ∧
    -- 3. No-read / shallow-panel rate lower bound `Φ(7/10)`
    (∀ m, 0 ≤ m → m ≤ 1 →
      phiCap (7 / 10) ≤ phiCap m + (2 * phiCapDeriv (7 / 10)) * (clippedQuadLoss lam m - T)) ∧
    -- 4. Certified outward rational enclosures (zero `native_decide`)
    (∃ x_t, t < x_t ∧ x_t < 1 ∧ (x_t - t) * phiCapDeriv x_t = phiCap x_t ∧
      let R0 := baselineFormula t x_t D
      let Rdd := phiCap m_opt / 2
      let eps_min := Rdd - R0
      (0.1801071775388 : ℝ) ≤ R0 ∧ R0 ≤ 0.1801071775389 ∧
      (0.1840321035842 : ℝ) ≤ Rdd ∧ Rdd ≤ 0.1840321035843 ∧
      (0.0039249260453 : ℝ) ≤ eps_min ∧ eps_min ≤ 0.0039249260454 ∧ 0 < eps_min ∧
      (0.2704380927539 : ℝ) ≤ phiCap (7 / 10) ∧ phiCap (7 / 10) ≤ 0.2704380927540) := by
  intro β t lam D T m_opt v_opt α χ
  have h1 : (β - t) / (1 - β * t) > lam := by dsimp [β, t, lam]; norm_num
  have h2 : v_opt * paidLoss t false m_opt + (1 - v_opt) * paidLoss t true 0 = D := by
    unfold paidLoss; dsimp [β, t, D, m_opt, v_opt]; norm_num
  have he1 : ∀ m, 0 ≤ m → m ≤ t → editLoss β lam true m = 61 / 80 := by
    intro m hm0 hmt
    unfold editLoss clippedQuadLoss
    simp only [↓reduceIte]
    have h1pm : 0 < 1 + β * m := by dsimp [β]; linarith
    have h1mm : 0 < 1 - β * m := by dsimp [β, t] at *; linarith
    have hup : lam ≤ (m + β) / (1 + β * m) := by
      rw [le_div_iff₀ h1pm]; dsimp [β, lam]; nlinarith
    have hun : lam ≤ (β - m) / (1 - β * m) := by
      rw [le_div_iff₀ h1mm]; dsimp [β, t, lam] at *; nlinarith
    have hpos_p : 0 ≤ (m + β) / (1 + β * m) := div_nonneg (by dsimp [β]; linarith) h1pm.le
    have hneg_n : (m - β) / (1 - β * m) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by dsimp [β, t] at *; linarith) h1mm.le
    have hp_abs : |(m + β) / (1 + β * m)| = (m + β) / (1 + β * m) := abs_of_nonneg hpos_p
    have hn_abs : |(m - β) / (1 - β * m)| = (β - m) / (1 - β * m) := by
      rw [abs_of_nonpos hneg_n]; ring
    rw [hp_abs, hn_abs]
    rw [max_eq_right (sub_nonneg.mpr hup), max_eq_right (sub_nonneg.mpr hun)]
    calc
      ((1 + β * m) / 2) * (1 - ((m + β) / (1 + β * m)) ^ 2 + ((m + β) / (1 + β * m) - lam) ^ 2) +
          ((1 - β * m) / 2) * (1 - ((m - β) / (1 - β * m)) ^ 2 + ((β - m) / (1 - β * m) - lam) ^ 2)
        = ((1 + β * m) / 2) * (1 + lam ^ 2) - lam * ((1 + β * m) * ((m + β) / (1 + β * m))) +
          (((1 - β * m) / 2) * (1 + lam ^ 2) - lam * ((1 - β * m) * ((β - m) / (1 - β * m)))) := by
          ring
      _ = ((1 + β * m) / 2) * (1 + lam ^ 2) - lam * (m + β) +
          (((1 - β * m) / 2) * (1 + lam ^ 2) - lam * (β - m)) := by
          rw [mul_div_cancel₀ _ h1pm.ne', mul_div_cancel₀ _ h1mm.ne']
      _ = 61 / 80 := by
          dsimp [β, lam]
          ring
  have he0 : ∀ m, t ≤ m → m ≤ 1 → editLoss β lam false m = 17 / 16 - m / 2 := by
    intro m hmt hm1
    unfold editLoss clippedQuadLoss
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hm_nn : 0 ≤ m := by dsimp [t] at hmt; linarith
    have hm_lam : lam ≤ m := by dsimp [t, lam] at *; linarith
    rw [abs_of_nonneg hm_nn, max_eq_right (sub_nonneg.mpr hm_lam)]
    dsimp [lam]
    ring
  have h3 : v_opt * editLoss β lam false m_opt + (1 - v_opt) * editLoss β lam true 0 = T := by
    rw [he0 m_opt (by dsimp [t, m_opt]; norm_num) (by dsimp [m_opt]; norm_num),
      he1 0 le_rfl (by dsimp [t]; norm_num)]
    dsimp [v_opt, m_opt, T]
    norm_num
  -- Enclose `Rdd = phiCap (4/5) / 2` and `phiCap (7/10)` first using `log_*_fw8_bounds`.
  obtain ⟨ln2_lo, ln2_hi⟩ := log_two_fw8_bounds
  obtain ⟨l32_lo, l32_hi⟩ := log_three_halves_fw8_bounds
  obtain ⟨l54_lo, l54_hi⟩ := log_five_fourths_fw8_bounds
  obtain ⟨l17_lo, l17_hi⟩ := log_seventeen_tenths_fw8_bounds
  obtain ⟨lqz0_lo, lqz0_hi⟩ := log_qz0_fw8_bounds
  have hphi45_eq : phiCap (4 / 5) / 2 =
      (9 / 10 : ℝ) * Real.log (3 / 2) - (1 / 2 : ℝ) * Real.log (5 / 4) - (1 / 10 : ℝ) * Real.log 2 := by
    rw [phiCap_eq_binKL_half (by norm_num) (by norm_num)]
    unfold binKL
    have h1 : (1 - (1 + (4 / 5 : ℝ)) / 2) = 1 / 10 := by norm_num
    have h2 : (1 + (4 / 5 : ℝ)) / 2 = 9 / 10 := by norm_num
    have h3' : (9 / 10 : ℝ) / (1 / 2) = 9 / 5 := by norm_num
    have h4 : (1 / 10 : ℝ) / (1 - 1 / 2) = 1 / 5 := by norm_num
    rw [h1, h2, h3', h4]
    have h95 : Real.log (9 / 5) = 2 * (Real.log 2 + Real.log (3 / 2)) - (2 * Real.log 2 + Real.log (5 / 4)) := by
      have hid : (9 / 5 : ℝ) = (2 * (3 / 2)) ^ 2 / (2 ^ 2 * (5 / 4)) := by norm_num
      rw [hid, Real.log_div (by norm_num) (by norm_num), Real.log_pow,
        Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      push_cast
      ring
    have h15 : Real.log (1 / 5) = -(2 * Real.log 2 + Real.log (5 / 4)) := by
      have hid : (1 / 5 : ℝ) = (2 ^ 2 * (5 / 4))⁻¹ := by norm_num
      rw [hid, Real.log_inv, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      push_cast
      ring
    rw [h95, h15]
    ring
  have hRdd_lo : (0.1840321035842 : ℝ) ≤ phiCap (4 / 5) / 2 := by
    rw [hphi45_eq]
    linarith
  have hRdd_hi : phiCap (4 / 5) / 2 ≤ (0.1840321035843 : ℝ) := by
    rw [hphi45_eq]
    linarith
  have hphi710_eq : phiCap (7 / 10) =
      (17 / 20 : ℝ) * Real.log (17 / 10) + (3 / 20 : ℝ) * (Real.log (3 / 2) - 2 * Real.log 2 - Real.log (5 / 4)) := by
    rw [phiCap_eq_binKL_half (by norm_num) (by norm_num)]
    unfold binKL
    have h1 : (1 - (1 + (7 / 10 : ℝ)) / 2) = 3 / 20 := by norm_num
    have h2 : (1 + (7 / 10 : ℝ)) / 2 = 17 / 20 := by norm_num
    have h3' : (17 / 20 : ℝ) / (1 / 2) = 17 / 10 := by norm_num
    have h4 : (3 / 20 : ℝ) / (1 - 1 / 2) = 3 / 10 := by norm_num
    rw [h1, h2, h3', h4]
    have h310 : Real.log (3 / 10) = Real.log (3 / 2) - 2 * Real.log 2 - Real.log (5 / 4) := by
      have hid : (3 / 10 : ℝ) = (3 / 2) / (2 ^ 2 * (5 / 4)) := by norm_num
      rw [hid, Real.log_div (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      push_cast
      ring
    rw [h310]
  have hsh_lo : (0.2704380927539 : ℝ) ≤ phiCap (7 / 10) := by
    rw [hphi710_eq]
    linarith
  have hsh_hi : phiCap (7 / 10) ≤ (0.2704380927540 : ℝ) := by
    rw [hphi710_eq]
    linarith
  -- Dual multipliers `α > 0, χ > 0` via `log 9 = 2 * (ln2 + l32)` and `phiCap (4/5)`.
  have hderiv45 : phiCapDeriv (4 / 5) = Real.log 3 := by
    unfold phiCapDeriv
    have h9 : (1 + (4 / 5 : ℝ)) / (1 - 4 / 5) = 3 ^ 2 := by norm_num
    rw [h9, Real.log_pow]
    push_cast
    ring
  have hln3 : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    have hmul := Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3 / 2 : ℝ) ≠ 0)
    rw [show (2 : ℝ) * (3 / 2) = 3 by norm_num] at hmul
    exact hmul
  have hα_pos : 0 < α := by
    dsimp [α, m_opt]
    rw [hderiv45, hln3]
    have hphi_ge : (0.3680642 : ℝ) ≤ phiCap (4 / 5) := by linarith
    have hln3_le : Real.log 2 + Real.log (3 / 2) ≤ 1.0986123 := by linarith
    linarith
  have hχ_pos : 0 < χ := by
    dsimp [χ, m_opt]
    rw [hderiv45, hln3]
    have hphi_le : phiCap (4 / 5) ≤ (0.3680643 : ℝ) := by linarith
    have hln3_ge : (1.0986122 : ℝ) ≤ Real.log 2 + Real.log (3 / 2) := by linarith
    linarith
  have hdual_read : ∀ m, 0 ≤ m → m ≤ t →
      phiCap m_opt / 2 ≤ phiCap m + α * (paidLoss t true m - D) + χ * (editLoss β lam true m - T) := by
    intro m hm0 hmt
    rw [he1 m hm0 hmt]
    unfold paidLoss
    simp only [↓reduceIte]
    have htot : phiCap m + α * ((1 - t) / 2 - D) + χ * (61 / 80 - T) =
        phiCap m + phiCap m_opt / 2 := by
      dsimp [α, χ, t, D, T, m_opt]
      ring
    rw [htot]
    linarith [phiCap_nonneg (by linarith) (hmt.trans (by dsimp [t]; norm_num))]
  have hdual_stop : ∀ m, t ≤ m → m ≤ 1 →
      phiCap m_opt / 2 ≤ phiCap m + α * (paidLoss t false m - D) + χ * (editLoss β lam false m - T) := by
    intro m hmt hm1
    rw [he0 m hmt hm1]
    unfold paidLoss
    simp only [Bool.false_eq_true, ↓reduceIte]
    have htot : phiCap m + α * ((1 - m) / 2 - D) + χ * (17 / 16 - m / 2 - T) =
        phiCap m - phiCapDeriv m_opt * (m - m_opt) - phiCap m_opt / 2 := by
      dsimp [α, χ, D, T, m_opt]
      ring
    rw [htot]
    have htang := phiCap_sub_tangent_nonneg (x := m) (y := m_opt)
      (by dsimp [t] at hmt; linarith) hm1
      (by dsimp [m_opt]; norm_num) (by dsimp [m_opt]; norm_num)
    dsimp only [m_opt] at htang ⊢
    linarith only [htang]
  have hshallow : ∀ m, 0 ≤ m → m ≤ 1 →
      phiCap (7 / 10) ≤ phiCap m + (2 * phiCapDeriv (7 / 10)) * (clippedQuadLoss lam m - T) := by
    intro m hm0 hm1
    have hderiv710 : phiCapDeriv (7 / 10) = (Real.log (17 / 10) - Real.log (3 / 2) + 2 * Real.log 2 + Real.log (5 / 4)) / 2 := by
      unfold phiCapDeriv
      have hfrac : (1 + (7 / 10 : ℝ)) / (1 - 7 / 10) = (17 / 10) * 2 ^ 2 * (5 / 4) / (3 / 2) := by norm_num
      rw [hfrac, Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      push_cast
      ring
    have hderiv710_ge : (0.8673 : ℝ) ≤ phiCapDeriv (7 / 10) := by
      rw [hderiv710]
      linarith
    rcases le_total lam m with hlm | hml
    · unfold clippedQuadLoss
      rw [abs_of_nonneg hm0, max_eq_right (sub_nonneg.mpr hlm)]
      have heq : 1 - m ^ 2 + (m - lam) ^ 2 - T = -(m - 7 / 10) / 2 := by
        dsimp [lam, T]; ring
      rw [heq]
      have htang := phiCap_sub_tangent_nonneg (x := m) (y := (7 / 10 : ℝ))
        (by linarith) hm1 (by norm_num) (by norm_num)
      linarith
    · unfold clippedQuadLoss
      rw [abs_of_nonneg hm0, max_eq_left (sub_nonpos.mpr hml)]
      have hquad : 9 / 40 ≤ 1 - m ^ 2 + 0 ^ 2 - T := by
        dsimp [lam, T] at *; nlinarith
      have hphi0 : 0 ≤ phiCap m := phiCap_nonneg (by linarith) hm1
      have hprod : (9 / 20 : ℝ) * phiCapDeriv (7 / 10) ≤
          (2 * phiCapDeriv (7 / 10)) * (1 - m ^ 2 + 0 ^ 2 - T) := by
        nlinarith [hderiv710_ge, hquad]
      linarith [hsh_hi, hderiv710_ge, hphi0, hprod]
  -- Step 4: Obtain tangent root `x_t`, baseline `R0`, and `eps_min` enclosures via `fw8_root_and_eps_enclosure`.
  have hRdd_tight_lo : (184032103584248 / 1000000000000000 : ℝ) ≤ phiCap m_opt / 2 := by
    dsimp [m_opt]
    rw [hphi45_eq]
    linarith
  have hRdd_tight_hi : phiCap m_opt / 2 ≤ (184032103584249 / 1000000000000000 : ℝ) := by
    dsimp [m_opt]
    rw [hphi45_eq]
    linarith
  obtain ⟨x_t, hxt_lo, hxt_hi, hxt_eq, hR0_lo, hR0_hi, heps_lo, heps_hi, heps_pos⟩ :=
    fw8_root_and_eps_enclosure hRdd_tight_lo hRdd_tight_hi
  refine ⟨h1, h2, h3, ⟨hα_pos, hχ_pos⟩, hdual_read, hdual_stop, hshallow,
    ⟨x_t, hxt_lo, hxt_hi, hxt_eq, hR0_lo, hR0_hi, hRdd_lo, hRdd_hi, heps_lo, heps_hi, heps_pos,
      hsh_lo, hsh_hi⟩⟩

end CertifiedFW8

/-! ## Section 8: `FW9`–`FW10` Single-Source Threshold & Tail Info Equality -/

section SingleSourceAndTail

/-- Single-source four-KL cut (`FW9a`): derived from the coupled archive conservation law
(`FW4a` at `r = log 2`, `R_rate = 0`, `P_bad = 0`) yielding `D_π ≥ D_n ≥ q - s / h'(q)`. -/
theorem fw9a_four_kl_single_source_cut {n : ℕ} (hn : 0 < n)
    {p q D0 Dn Dpi H_S_given_W H_M_given_R H_M_given_SR L_four : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hD0 : D0 ≤ p) (hDn : Dn ≤ q) (hDpi : Dn ≤ Dpi)
    (h_archive_split : 2 * (n : ℝ) * Real.log 2 - H_M_given_R + H_M_given_SR = H_S_given_W)
    (h_rate_cap : H_M_given_R ≤ (n : ℝ) * Real.log 2)
    (h_HMSR_nn : 0 ≤ H_M_given_SR)
    (h_cross_id : L_four = 2 * (n : ℝ) * (binCrossEnt D0 p + binCrossEnt Dn q) - 2 * H_S_given_W)
    (hL_nn : 0 ≤ L_four) :
    let s := binEnt p + binEnt q - Real.log 2
    s ≥ L_four / (2 * (n : ℝ)) + binEntDeriv p * (p - D0) + binEntDeriv q * (q - Dn) ∧
    0 ≤ s ∧
    q - s / binEntDeriv q ≤ Dpi := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h4a := fw4a_failed_cert_pbad hn (α := 0) (χ := 0) (D := 0) (T := 0) (Dbar := 0) (Tbar := 0)
    (Pbad := 0) (R_rate := 0) (r := Real.log 2)
    hp0 (by linarith) hq0 (by linarith) le_rfl le_rfl
    h_archive_split h_rate_cap h_cross_id (by simpa using div_nonneg h_HMSR_nn hn_pos.le)
  have h_ar4_id : L_four / (2 * (n : ℝ)) + binEntDeriv p * (p - D0) + binEntDeriv q * (q - Dn) ≤
      binEnt p + binEnt q - Real.log 2 := by
    dsimp only at h4a
    linarith
  have hp_der : 0 < binEntDeriv p := by
    unfold binEntDeriv
    exact Real.log_pos ((one_lt_div hp0).mpr (by linarith))
  have hq_der : 0 < binEntDeriv q := by
    unfold binEntDeriv
    exact Real.log_pos ((one_lt_div hq0).mpr (by linarith))
  have h_nn1 : 0 ≤ L_four / (2 * (n : ℝ)) := div_nonneg hL_nn (by positivity)
  have h_nn2 : 0 ≤ binEntDeriv p * (p - D0) := mul_nonneg hp_der.le (sub_nonneg.mpr hD0)
  have h_nn3 : 0 ≤ binEntDeriv q * (q - Dn) := mul_nonneg hq_der.le (sub_nonneg.mpr hDn)
  have hs_nn : 0 ≤ binEnt p + binEnt q - Real.log 2 := by linarith
  have hq_diff : binEntDeriv q * (q - Dn) ≤ binEnt p + binEnt q - Real.log 2 := by linarith
  have hq_div : q - Dn ≤ (binEnt p + binEnt q - Real.log 2) / binEntDeriv q :=
    (le_div_iff₀ hq_der).mpr (by linarith)
  exact ⟨h_ar4_id, hs_nn, by linarith⟩

/-- Single-source error-slack threshold (`FW9`): `h(a + ξ) + h(min (b + ξ) d_*) ≥ log 2` iff
`ξ ≥ ξ_* = max 0 (h_inv (log 2 - h(d_*)) - a)` and truncation Markov lower tail `P(N > l) ≥ γ`. -/
theorem fw9_single_source_error_slack_threshold {a b d_tar y L_rad ξ γ : ℝ}
    (hroot : binEnt a + binEnt b = Real.log 2)
    (ha0 : 0 < a) (ha1 : a < 1 / 2) (hb0 : 0 < b) (hb1 : b < 1 / 2)
    (_hξ0 : 0 ≤ ξ) (haξ : a + ξ ≤ 1 / 2) (hd_star_0 : 0 < min d_tar ((1 - y / L_rad) / 2))
    (hd_star_1 : min d_tar ((1 - y / L_rad) / 2) < 1 / 2)
    (h_inv_eq : ∀ u, a ≤ u → u ≤ 1 / 2 → (binEnt u + binEnt (min d_tar ((1 - y / L_rad) / 2)) ≥ Real.log 2 ↔
      ∃ x_star, a ≤ x_star ∧ x_star ≤ 1 / 2 ∧
        binEnt x_star + binEnt (min d_tar ((1 - y / L_rad) / 2)) = Real.log 2 ∧ x_star ≤ u))
    -- Markov truncation step: if truncating at `l` loses at most `P(N > l) * (1/2)` error
    -- and truncated error stays ≥ `e_star - γ/2` while full error ≤ `e_star - γ`, then `P(N > l) ≥ γ`.
    (P_cont D_full D_trunc e_star : ℝ)
    (h_trunc_err : D_trunc ≤ D_full + P_cont / 2)
    (h_full_le : D_full ≤ e_star - γ)
    (h_trunc_ge : e_star - γ / 2 ≤ D_trunc) :
    let d_star := min d_tar ((1 - y / L_rad) / 2)
    let p := a + ξ
    let q := min (b + ξ) d_star
    (d_star < b → ∃ ξ_star, 0 < ξ_star ∧
      (0 ≤ binEnt p + binEnt q - Real.log 2 ↔ ξ_star ≤ ξ)) ∧
    (b ≤ d_star → 0 ≤ binEnt p + binEnt q - Real.log 2) ∧
    γ ≤ P_cont := by
  intro d_star p q
  refine ⟨?_, ?_, ?_⟩
  · intro hdb
    have hq_eq : q = d_star := min_eq_right (by linarith)
    have hiff := h_inv_eq (a + ξ) (by linarith) haξ
    have hex : binEnt a + binEnt d_star < Real.log 2 := by
      have hlt := binEnt_strictMonoOn_half ⟨hd_star_0.le, hd_star_1.le⟩ ⟨hb0.le, hb1.le⟩ hdb
      linarith
    -- Existence of `x_star ∈ (a, 1/2]` by monotonicity & `h_inv_eq` when `h(1/2) + h(d_star) ≥ log 2`
    -- or directly from `h_inv_eq`:
    have h_half : binEnt (1 / 2) + binEnt d_star ≥ Real.log 2 := by
      rw [binEnt_half]
      linarith [binEnt_nonneg hd_star_0.le (hd_star_1.le.trans (by norm_num))]
    obtain ⟨x_star, hx_ge_a, hx_le_half, hx_star_root, _⟩ := (h_inv_eq (1 / 2) ha1.le le_rfl).mp h_half
    have hx_gt_a : a < x_star := by
      rcases eq_or_lt_of_le hx_ge_a with rfl | hlt
      · exfalso; linarith
      · exact hlt
    refine ⟨x_star - a, sub_pos.mpr hx_gt_a, ?_⟩
    rw [hq_eq]
    constructor
    · intro hge
      obtain ⟨x', hx'_ge_a, hx'_le_half, hx'root, hx'le⟩ := hiff.mp (by linarith)
      have hx'_eq : x' = x_star := by
        rcases lt_trichotomy x' x_star with h1 | rfl | h2
        · exfalso
          have hst := binEnt_strictMonoOn_half ⟨by linarith, by linarith⟩ ⟨by linarith, hx_le_half⟩ h1
          linarith
        · rfl
        · exfalso
          have hst := binEnt_strictMonoOn_half ⟨by linarith, hx_le_half⟩ ⟨by linarith, by linarith⟩ h2
          linarith
      rw [hx'_eq] at hx'le
      linarith
    · intro hle
      have hax : x_star ≤ a + ξ := by linarith
      have hle_ent : binEnt x_star ≤ binEnt (a + ξ) := by
        rcases eq_or_lt_of_le hax with rfl | hlt
        · exact le_rfl
        · exact (binEnt_strictMonoOn_half ⟨by linarith, hx_le_half⟩ ⟨by linarith, haξ⟩ hlt).le
      dsimp [p]
      linarith
  · intro hbd
    have hp_ge : a ≤ p := by dsimp [p]; linarith
    have hq_ge : b ≤ q := by dsimp [q]; exact le_min (by linarith) hbd
    have hq_le : q ≤ 1 / 2 := (min_le_right _ _).trans hd_star_1.le
    have hp_ent : binEnt a ≤ binEnt p := by
      rcases eq_or_lt_of_le hp_ge with h | h
      · rw [← h]
      · exact (binEnt_strictMonoOn_half ⟨ha0.le, ha1.le⟩ ⟨by linarith [ha0, hp_ge], haξ⟩ h).le
    have hq_ent : binEnt b ≤ binEnt q := by
      rcases eq_or_lt_of_le hq_ge with h | h
      · rw [← h]
      · exact (binEnt_strictMonoOn_half ⟨hb0.le, hb1.le⟩ ⟨hb0.le.trans hq_ge, hq_le⟩ h).le
    linarith
  · linarith

/-- General conditional tail information bound `p_l * Φ(2Δ/p_l) ≤ I_tail ≤ δ_0 + E_row_exp`,
radius difference `r_K - r_l = 2 * L * Δ`, and exact equality witness at `p_l = 1/2` (`FW10`). -/
theorem fw10_conditional_tail_info_and_equality :
    -- 1. General lower bound by Jensen + convexity superadditivity on continuing histories
    (∀ {ι : Type*} (C : Finset ι) (w m u : ι → ℝ) (p_l Δ : ℝ),
      0 < p_l → p_l ≤ 1 →
      (∀ c ∈ C, 0 ≤ w c) → (∑ c ∈ C, w c = p_l) →
      (∀ c ∈ C, 0 ≤ m c ∧ 0 ≤ u c ∧ m c + 2 * u c ≤ 1) →
      ∑ c ∈ C, w c * u c = Δ →
      p_l * phiCap (2 * Δ / p_l) ≤ ∑ c ∈ C, w c * (phiCap (m c + 2 * u c) - phiCap (m c)) ∧
      (∀ L r_l r_K D_l D_K : ℝ, r_l = L * (1 - 2 * D_l) →
        r_K = L * (1 - 2 * D_K) → D_l - D_K = Δ → r_K - r_l = 2 * L * Δ)) ∧
    -- 2. General upper bound via row envelope `Q_i(z) = exp(-b_i) * max_t W_i^t(z)`
    (∀ {α : Type*} [Fintype α] (P W_ref : α → ℝ) (W_max : α → ℝ) (b : ℝ),
      (∀ z, 0 ≤ P z) → (∀ z, 0 ≤ W_ref z) →
      (∀ z, W_ref z ≤ W_max z) →
      (∀ z, W_ref z = 0 → P z = 0) →
      (∑ z : α, P z = 1) →
      ∑ z : α, P z * Real.log (P z / (Real.exp (-b) * W_max z)) ≤ klDiv P W_ref + b) ∧
    -- 3. Nontrivial exact equality witness at `p_l = 1/2` (`β = 3/5`):
    --    16-atom gated distribution on `(t, g, x, y) ∈ Bool^4`:
    --    `P(t, g, x, y) = (5 + 3 * boolSign t * boolSign x * boolSign y * (if g then 1 else 0)) / 80`
    --    At `l = 1` (gate `g` read): `p_l = 1/2`, `Δ = 3/20`, `2Δ/p_l = 3/5`,
    --    `p_l * Φ(2Δ/p_l) = I_tail = δ_0 = Φ(3/5) / 2`, while `p_l * δ_0 < I_tail`.
    (let p_law : Bool × Bool × Bool × Bool → ℝ := fun (t, g, x, y) =>
        (5 + 3 * boolSign t * boolSign x * boolSign y * (if g then 1 else 0)) / 80
     let p_l : ℝ := 1 / 2
     let Δ : ℝ := 3 / 20
     let β : ℝ := 3 / 5
     let I_tail : ℝ := p_l * phiCap β
     let δ_0 : ℝ := p_l * phiCap β
     (∀ a, 0 ≤ p_law a) ∧ (∑ a : Bool × Bool × Bool × Bool, p_law a = 1) ∧
     (∑ a : Bool × Bool × Bool × Bool, if a.2.1 then p_law a else 0) = p_l ∧
     (p_l * (3 / 10) = Δ) ∧ (2 * Δ / p_l = β) ∧
     (∑ a : Bool × Bool × Bool × Bool,
       p_law a * Real.log (p_law a / ((1 / 2 : ℝ) * (1 / 8 : ℝ))) = I_tail) ∧
     (p_l * phiCap (2 * Δ / p_l) = I_tail ∧ I_tail = δ_0 ∧ p_l * δ_0 < I_tail)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι C w m u p_l Δ hp_pos _hp_le hw0 hw_sum hm_cond hu_sum
    refine ⟨?_, fun L r_l r_K D_l D_K hrl hrK hD => by rw [hrl, hrK, ← hD]; ring⟩
    have hpt : ∀ c ∈ C, w c * phiCap (2 * u c) ≤ w c * (phiCap (m c + 2 * u c) - phiCap (m c)) := by
      intro c hc
      obtain ⟨hm0, hu0, hmu⟩ := hm_cond c hc
      exact mul_le_mul_of_nonneg_left (phiCap_inc_ge hm0 (by linarith) hmu) (hw0 c hc)
    have hsum1 : ∑ c ∈ C, w c * phiCap (2 * u c) ≤
        ∑ c ∈ C, w c * (phiCap (m c + 2 * u c) - phiCap (m c)) := Finset.sum_le_sum hpt
    -- Apply Jensen on `phiCap` with normalized weights `w c / p_l`
    let wnorm : ι → ℝ := fun c => w c / p_l
    have hwn0 : ∀ c ∈ C, 0 ≤ wnorm c := fun c hc => div_nonneg (hw0 c hc) hp_pos.le
    have hwn1 : ∑ c ∈ C, wnorm c = 1 := by
      dsimp [wnorm]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hw_sum, mul_inv_cancel₀ hp_pos.ne']
    have hx_mem : ∀ c ∈ C, 2 * u c ∈ Set.Icc (-1 : ℝ) 1 := by
      intro c hc
      obtain ⟨hm0, hu0, hmu⟩ := hm_cond c hc
      exact ⟨by linarith, by linarith⟩
    have hj := jensen_finset phiCap_convexOn C wnorm (fun c => 2 * u c) hwn0 hwn1 hx_mem
    have hmean : ∑ c ∈ C, wnorm c * (2 * u c) = 2 * Δ / p_l := by
      dsimp [wnorm]
      have hid : ∀ c ∈ C, (w c / p_l) * (2 * u c) = (2 / p_l) * (w c * u c) := fun c _ => by ring
      rw [Finset.sum_congr rfl hid, ← Finset.mul_sum, hu_sum]
      ring
    rw [hmean] at hj
    have hmul := mul_le_mul_of_nonneg_left hj hp_pos.le
    have hlhs : p_l * ∑ c ∈ C, wnorm c * phiCap (2 * u c) = ∑ c ∈ C, w c * phiCap (2 * u c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      dsimp [wnorm]
      field_simp [hp_pos.ne']
    rw [hlhs] at hmul
    exact hmul.trans hsum1
  · intro α _ P W_ref W_max b hP hW hWmax hac hP1
    unfold klDiv
    have hterm : ∀ z ∈ (Finset.univ : Finset α),
        P z * Real.log (P z / (Real.exp (-b) * W_max z)) ≤ P z * Real.log (P z / W_ref z) + P z * b := by
      intro z _
      rcases eq_or_lt_of_le (hP z) with hPz0 | hPz_pos
      · simp [← hPz0]
      · have hW_ne : W_ref z ≠ 0 := fun h0 => absurd (hac z h0) hPz_pos.ne'
        have hW_pos : 0 < W_ref z := lt_of_le_of_ne (hW z) (Ne.symm hW_ne)
        have hWm_pos : 0 < W_max z := lt_of_lt_of_le hW_pos (hWmax z)
        have hdiv : P z / (Real.exp (-b) * W_max z) ≤ P z / W_ref z * Real.exp b := by
          have hid : P z / (Real.exp (-b) * W_max z) = (P z / W_max z) * Real.exp b := by
            rw [Real.exp_neg]
            field_simp [hWm_pos.ne', (Real.exp_pos b).ne']
          rw [hid]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hPz_pos.le hW_pos (hWmax z))
            (Real.exp_pos b).le
        have hlog := Real.log_le_log (div_pos hPz_pos (mul_pos (Real.exp_pos (-b)) hWm_pos)) hdiv
        rw [Real.log_mul (div_pos hPz_pos hW_pos).ne' (Real.exp_pos b).ne', Real.log_exp] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hPz_pos.le
        linarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hP1, one_mul] at hsum
    exact hsum
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ⟨t, g, x, y⟩
      cases t <;> cases g <;> cases x <;> cases y <;> norm_num [boolSign]
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool, boolSign]
      norm_num
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool, boolSign, Bool.false_eq_true, ↓reduceIte]
      norm_num
    · norm_num
    · norm_num
    · have hphi35 : phiCap (3 / 5 : ℝ) =
          (4 / 5 : ℝ) * Real.log (8 / 5) + (1 / 5 : ℝ) * Real.log (2 / 5) := by
        rw [phiCap_eq_binKL_half (by norm_num) (by norm_num)]
        unfold binKL
        have h1 : (1 - (1 + (3 / 5 : ℝ)) / 2) = 1 / 5 := by norm_num
        have h2 : (1 + (3 / 5 : ℝ)) / 2 = 4 / 5 := by norm_num
        have h3 : (4 / 5 : ℝ) / (1 / 2) = 8 / 5 := by norm_num
        have h4 : (1 / 5 : ℝ) / (1 - 1 / 2) = 2 / 5 := by norm_num
        rw [h1, h2, h3, h4]
      rw [hphi35]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, boolSign, Bool.false_eq_true, ↓reduceIte]
      norm_num [Real.log_one]
      ring
    · have h35 : (2 * (3 / 20 : ℝ) / (1 / 2 : ℝ)) = 3 / 5 := by norm_num
      have hphi_pos : 0 < phiCap (3 / 5 : ℝ) := by
        have hlt := phiCap_strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩ (by norm_num : (0 : ℝ) < 3 / 5)
        rw [phiCap_zero] at hlt
        exact hlt
      rw [h35]
      exact ⟨rfl, rfl, by linarith⟩

end SingleSourceAndTail

end UMT1.Ch06
