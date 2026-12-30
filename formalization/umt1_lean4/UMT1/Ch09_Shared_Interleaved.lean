module

public import UMT1.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Chapter 9: Shared Hard Caps & Free Interleaving (`UMT1.Ch09`)

Formalization of `UMT_ACCEPTANCE_MATRIX.md` §6 (`SC1`–`SC4`), §6b (`SC5`–`SC6a`),
and §6c (`SC7`–`SC7b`, `FI1`–`FI5`).

All theorems depend strictly on Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`
or `[]`), with zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, and
zero linter warnings under `weak.linter.mathlibStandardSet = true`.

Note on §7 (`SC4` Open Frontier): `SC4` here proves the scoped necessary and sufficient
asymptotic order up to uniform comparison constants in the ordered single-archive protocol,
without claiming optimal general comparison constants or arbitrary multi-panel side channels.
-/

@[expose] public section

namespace UMT1.Ch09

open UMT1
open scoped BigOperators

/-! ## Section 1: Analytic Capacity & Logarithmic Depth Primitives -/

section AnalyticPrimitives

/-- Derivative of `phiCapDeriv` on `(-1, 1)` equals `phiCapSecondDeriv x = 1 / (1 - x^2)`. -/
lemma hasDerivAt_phiCapDeriv {x : ℝ} (hx_lo : -1 < x) (hx_hi : x < 1) :
    HasDerivAt phiCapDeriv (phiCapSecondDeriv x) x := by
  have h1px : 0 < 1 + x := by linarith
  have h1mx : 0 < 1 - x := by linarith
  let f : ℝ → ℝ := fun y => (1 / 2 : ℝ) * (Real.log (1 + y) - Real.log (1 - y))
  have hfeq : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, f y = phiCapDeriv y := by
    intro y hy
    have hy1 : 0 < 1 + y := by linarith [hy.1]
    have hy2 : 0 < 1 - y := by linarith [hy.2]
    dsimp [f]
    unfold phiCapDeriv
    rw [Real.log_div hy1.ne' hy2.ne']
  have hd1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
    have hadd : HasDerivAt (fun y : ℝ => 1 + y) 1 x :=
      (hasDerivAt_id x).const_add (1 : ℝ)
    simpa [one_div] using hadd.log h1px.ne'
  have hd2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((-1) / (1 - x)) x := by
    have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hlog := hsub.log h1mx.ne'
    simpa [div_eq_mul_inv] using hlog
  have hcomb : HasDerivAt f ((1 / 2 : ℝ) * (1 / (1 + x) - (-1) / (1 - x))) x :=
    (hd1.fun_sub hd2).const_mul (1 / 2 : ℝ)
  have h1mx2 : 1 - x ^ 2 ≠ 0 := by nlinarith
  have hderiv_eq : (1 / 2 : ℝ) * (1 / (1 + x) - (-1) / (1 - x)) = phiCapSecondDeriv x := by
    unfold phiCapSecondDeriv
    field_simp [h1px.ne', h1mx.ne', h1mx2]
    ring
  rw [hderiv_eq] at hcomb
  have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds x := isOpen_Ioo.mem_nhds ⟨hx_lo, hx_hi⟩
  exact hcomb.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem hmem (fun y hy => (hfeq y hy).symm))

/-- Continuous extension of `phiCap` on `ℝ`. -/
lemma continuous_phiCap : Continuous phiCap := by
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

private lemma hasDerivAt_sub_sq (z y : ℝ) :
    HasDerivAt (fun t : ℝ => (t - z) ^ 2) (2 * (y - z)) y := by
  have hd := ((hasDerivAt_id' y).sub_const z).fun_pow 2
  exact hd.congr_deriv (by norm_num)

private lemma hasDerivAt_linear_sub (c z y : ℝ) :
    HasDerivAt (fun t : ℝ => c * (t - z)) c y := by
  have hd := ((hasDerivAt_id' y).sub_const z).const_mul c
  exact hd.congr_deriv (by ring)

private lemma hasDerivAt_div_one_sub_sq (y : ℝ) (hy : 1 - y ^ 2 ≠ 0) :
    HasDerivAt (fun t : ℝ => t / (1 - t ^ 2)) ((1 + y ^ 2) / (1 - y ^ 2) ^ 2) y := by
  have hden : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * y) y := by
    have hd := ((hasDerivAt_id' y).fun_pow 2).const_sub (1 : ℝ)
    exact hd.congr_deriv (by norm_num)
  exact ((hasDerivAt_id' y).fun_div hden hy).congr_deriv (by field_simp [hy]; ring)

private lemma hasDerivAt_sq_div_two_one_sub_sq (y : ℝ) (hy : 1 - y ^ 2 ≠ 0) :
    HasDerivAt (fun t : ℝ => t ^ 2 / (2 * (1 - t ^ 2))) (y / (1 - y ^ 2) ^ 2) y := by
  have hnum : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by
    have hd := (hasDerivAt_id' y).fun_pow 2
    exact hd.congr_deriv (by norm_num)
  have hden : HasDerivAt (fun t : ℝ => 2 * (1 - t ^ 2)) (-4 * y) y := by
    have hd := (((hasDerivAt_id' y).fun_pow 2).const_sub (1 : ℝ)).const_mul (2 : ℝ)
    exact hd.congr_deriv (by norm_num; ring)
  have hden_ne : 2 * (1 - y ^ 2) ≠ 0 := mul_ne_zero (by norm_num) hy
  exact (hnum.fun_div hden hden_ne).congr_deriv (by field_simp [hy]; ring)

/-- Uniform quadratic Taylor lower bound for `phiCap` around any interior center `z ∈ (-1, 1)`
and any target `m ∈ [-1, 1]`: `phiCap z + phiCapDeriv z * (m - z) + (m - z)^2 / 2 ≤ phiCap m`. -/
theorem phiCap_quadratic_lower {z m : ℝ}
    (hz_lo : -1 < z) (hz_hi : z < 1) (hm_lo : -1 ≤ m) (hm_hi : m ≤ 1) :
    phiCap z + phiCapDeriv z * (m - z) + (1 / 2 : ℝ) * (m - z) ^ 2 ≤ phiCap m := by
  let h : ℝ → ℝ := fun y => phiCapDeriv y - y
  have hh_mono : MonotoneOn h (Set.Ioo (-1 : ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo (-1 : ℝ) 1)
      (f' := fun y => phiCapSecondDeriv y - 1) ?_ ?_ ?_
    · intro y hy
      exact ((hasDerivAt_phiCapDeriv hy.1 hy.2).fun_sub (hasDerivAt_id y)).continuousAt.continuousWithinAt
    · intro y hy
      have hy' : y ∈ Set.Ioo (-1 : ℝ) 1 := by simpa [interior_Ioo] using hy
      exact ((hasDerivAt_phiCapDeriv hy'.1 hy'.2).fun_sub (hasDerivAt_id y)).hasDerivWithinAt
    · intro y hy
      have hy' : y ∈ Set.Ioo (-1 : ℝ) 1 := by simpa [interior_Ioo] using hy
      have h1my2 : 0 < 1 - y ^ 2 := by nlinarith [hy'.1, hy'.2]
      unfold phiCapSecondDeriv
      have hsub : 1 / (1 - y ^ 2) - 1 = y ^ 2 / (1 - y ^ 2) := by
        field_simp [h1my2.ne']
        ring
      rw [hsub]
      positivity
  let g : ℝ → ℝ := fun y => phiCap y - phiCap z - phiCapDeriv z * (y - z) - (1 / 2 : ℝ) * (y - z) ^ 2
  have hg_cont : Continuous g := by
    dsimp [g]
    exact ((continuous_phiCap.sub continuous_const).sub
      (continuous_const.mul (continuous_id.sub continuous_const))).sub
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))
  have hg_deriv : ∀ y ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt g (phiCapDeriv y - phiCapDeriv z - (y - z)) y := by
    intro y hy
    have h1 := hasDerivAt_phiCap hy.1 hy.2
    have h3 := hasDerivAt_linear_sub (phiCapDeriv z) z y
    have h4 := (hasDerivAt_sub_sq z y).const_mul (1 / 2 : ℝ)
    exact (((h1.sub_const (phiCap z)).sub h3).sub h4).congr_deriv (by ring)
  have hgz : g z = 0 := by simp [g]
  rcases le_total z m with hzm | hmz
  · have hg_mono : MonotoneOn g (Set.Icc z m) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc z m)
        (f' := fun y => phiCapDeriv y - phiCapDeriv z - (y - z))
        hg_cont.continuousOn ?_ ?_
      · intro y hy
        have hy' : y ∈ Set.Ioo z m := by simpa [interior_Icc] using hy
        have hy_oo : y ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hy'.1, hz_lo], by linarith [hy'.2, hm_hi]⟩
        exact (hg_deriv y hy_oo).hasDerivWithinAt
      · intro y hy
        have hy' : y ∈ Set.Ioo z m := by simpa [interior_Icc] using hy
        have hy_oo : y ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hy'.1, hz_lo], by linarith [hy'.2, hm_hi]⟩
        have hle := hh_mono ⟨hz_lo, hz_hi⟩ hy_oo hy'.1.le
        dsimp [h] at hle
        linarith
    have hle := hg_mono ⟨le_rfl, hzm⟩ ⟨hzm, le_rfl⟩ hzm
    dsimp [g] at hle
    linarith [hgz]
  · have hg_anti : AntitoneOn g (Set.Icc m z) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc m z)
        (f' := fun y => phiCapDeriv y - phiCapDeriv z - (y - z))
        hg_cont.continuousOn ?_ ?_
      · intro y hy
        have hy' : y ∈ Set.Ioo m z := by simpa [interior_Icc] using hy
        have hy_oo : y ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hy'.1, hm_lo], by linarith [hy'.2, hz_hi]⟩
        exact (hg_deriv y hy_oo).hasDerivWithinAt
      · intro y hy
        have hy' : y ∈ Set.Ioo m z := by simpa [interior_Icc] using hy
        have hy_oo : y ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hy'.1, hm_lo], by linarith [hy'.2, hz_hi]⟩
        have hle := hh_mono hy_oo ⟨hz_lo, hz_hi⟩ hy'.2.le
        dsimp [h] at hle
        linarith
    have hle := hg_anti ⟨le_rfl, hmz⟩ ⟨hmz, le_rfl⟩ hmz
    dsimp [g] at hle
    linarith [hgz]

lemma phiCap_zero : phiCap 0 = 0 := by
  unfold phiCap binEnt
  norm_num
  rw [one_div, Real.log_inv]
  ring

lemma phiCapDeriv_zero : phiCapDeriv 0 = 0 := by
  unfold phiCapDeriv
  norm_num

/-- Uniform curvature bounds on `phiCapDeriv` and `phiCap` for `0 ≤ v < 1`:
`v ≤ phiCapDeriv v ≤ v / (1 - v^2)` and `v^2 / 2 ≤ phiCap v ≤ v^2 / (2 * (1 - v^2))`. -/
theorem phiCap_and_deriv_bounds {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    v ≤ phiCapDeriv v ∧
    phiCapDeriv v ≤ v / (1 - v ^ 2) ∧
    v ^ 2 / 2 ≤ phiCap v ∧
    phiCap v ≤ v ^ 2 / (2 * (1 - v ^ 2)) := by
  have hderiv_lo : v ≤ phiCapDeriv v := by
    let f : ℝ → ℝ := fun y => phiCapDeriv y - y
    have hf_mono : MonotoneOn f (Set.Icc 0 v) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 v)
        (f' := fun y => phiCapSecondDeriv y - 1) ?_ ?_ ?_
      · intro y hy
        have hy_oo : y ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2, hv1]⟩
        exact ((hasDerivAt_phiCapDeriv hy_oo.1 hy_oo.2).fun_sub (hasDerivAt_id y)).continuousAt.continuousWithinAt
      · intro y hy
        have hy' : y ∈ Set.Ioo 0 v := by simpa [interior_Icc] using hy
        have hy_oo : y ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hy'.1], by linarith [hy'.2, hv1]⟩
        exact ((hasDerivAt_phiCapDeriv hy_oo.1 hy_oo.2).fun_sub (hasDerivAt_id y)).hasDerivWithinAt
      · intro y hy
        have hy' : y ∈ Set.Ioo 0 v := by simpa [interior_Icc] using hy
        have hy_lt : y < 1 := lt_trans hy'.2 hv1
        have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy'.1, hy_lt]
        unfold phiCapSecondDeriv
        have hsub : 1 / (1 - y ^ 2) - 1 = y ^ 2 / (1 - y ^ 2) := by
          field_simp [hpos.ne']
          ring
        rw [hsub]
        positivity
    have hf0 : f 0 = 0 := by simp [f, phiCapDeriv_zero]
    have hle := hf_mono ⟨le_rfl, hv0⟩ ⟨hv0, le_rfl⟩ hv0
    dsimp [f] at hle
    linarith [hf0]
  have hderiv_hi : phiCapDeriv v ≤ v / (1 - v ^ 2) := by
    let g : ℝ → ℝ := fun y => y / (1 - y ^ 2) - phiCapDeriv y
    have hg_mono : MonotoneOn g (Set.Icc 0 v) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 v)
        (f' := fun y => (1 + y ^ 2) / (1 - y ^ 2) ^ 2 - phiCapSecondDeriv y) ?_ ?_ ?_
      · intro y hy
        have hy_lt : y < 1 := lt_of_le_of_lt hy.2 hv1
        have hy_lo : -1 < y := by linarith [hy.1]
        have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy_lt]
        have hq := hasDerivAt_div_one_sub_sq y hpos.ne'
        exact (hq.fun_sub (hasDerivAt_phiCapDeriv hy_lo hy_lt)).continuousAt.continuousWithinAt
      · intro y hy
        have hy' : y ∈ Set.Ioo 0 v := by simpa [interior_Icc] using hy
        have hy_lt : y < 1 := lt_trans hy'.2 hv1
        have hy_lo : -1 < y := by linarith [hy'.1]
        have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy'.1, hy_lt]
        have hq := hasDerivAt_div_one_sub_sq y hpos.ne'
        exact (hq.fun_sub (hasDerivAt_phiCapDeriv hy_lo hy_lt)).hasDerivWithinAt
      · intro y hy
        have hy' : y ∈ Set.Ioo 0 v := by simpa [interior_Icc] using hy
        have hy_lt : y < 1 := lt_trans hy'.2 hv1
        have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy'.1, hy_lt]
        unfold phiCapSecondDeriv
        have hsub : (1 + y ^ 2) / (1 - y ^ 2) ^ 2 - 1 / (1 - y ^ 2) =
            2 * y ^ 2 / (1 - y ^ 2) ^ 2 := by
          field_simp [hpos.ne']
          ring
        rw [hsub]
        positivity
    have hg0 : g 0 = 0 := by dsimp [g]; rw [phiCapDeriv_zero]; norm_num
    have hle := hg_mono ⟨le_rfl, hv0⟩ ⟨hv0, le_rfl⟩ hv0
    dsimp [g] at hle
    norm_num [phiCapDeriv_zero] at hle
    linarith
  have hphi_lo : v ^ 2 / 2 ≤ phiCap v := phiCap_bounds hv0 hv1
  have hphi_hi : phiCap v ≤ v ^ 2 / (2 * (1 - v ^ 2)) := by
    let p : ℝ → ℝ := fun y => y ^ 2 / (2 * (1 - y ^ 2)) - phiCap y
    have hp_mono : MonotoneOn p (Set.Icc 0 v) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 v)
        (f' := fun y => y / (1 - y ^ 2) ^ 2 - phiCapDeriv y) ?_ ?_ ?_
      · intro y hy
        have hy_lt : y < 1 := lt_of_le_of_lt hy.2 hv1
        have hy_lo : -1 < y := by linarith [hy.1]
        have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy_lt]
        have hq := hasDerivAt_sq_div_two_one_sub_sq y hpos.ne'
        exact (hq.fun_sub (hasDerivAt_phiCap hy_lo hy_lt)).continuousAt.continuousWithinAt
      · intro y hy
        have hy' : y ∈ Set.Ioo 0 v := by simpa [interior_Icc] using hy
        have hy_lt : y < 1 := lt_trans hy'.2 hv1
        have hy_lo : -1 < y := by linarith [hy'.1]
        have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy'.1, hy_lt]
        have hq := hasDerivAt_sq_div_two_one_sub_sq y hpos.ne'
        exact (hq.fun_sub (hasDerivAt_phiCap hy_lo hy_lt)).hasDerivWithinAt
      · intro y hy
        have hy' : y ∈ Set.Ioo 0 v := by simpa [interior_Icc] using hy
        have hy_lt : y < 1 := lt_trans hy'.2 hv1
        have hy_lo : -1 < y := by linarith [hy'.1]
        have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy'.1, hy_lt]
        have hderiv_y : phiCapDeriv y ≤ y / (1 - y ^ 2) := by
          have hy0 : 0 ≤ y := hy'.1.le
          let g2 : ℝ → ℝ := fun t => t / (1 - t ^ 2) - phiCapDeriv t
          have hg2_mono : MonotoneOn g2 (Set.Icc 0 y) := by
            refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 y)
              (f' := fun t => (1 + t ^ 2) / (1 - t ^ 2) ^ 2 - phiCapSecondDeriv t) ?_ ?_ ?_
            · intro t ht
              have ht_lt : t < 1 := lt_of_le_of_lt ht.2 hy_lt
              have ht_lo : -1 < t := by linarith [ht.1]
              have htpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht_lt]
              have hq := hasDerivAt_div_one_sub_sq t htpos.ne'
              exact (hq.fun_sub (hasDerivAt_phiCapDeriv ht_lo ht_lt)).continuousAt.continuousWithinAt
            · intro t ht
              have ht' : t ∈ Set.Ioo 0 y := by simpa [interior_Icc] using ht
              have ht_lt : t < 1 := lt_trans ht'.2 hy_lt
              have ht_lo : -1 < t := by linarith [ht'.1]
              have htpos : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht_lt]
              have hq := hasDerivAt_div_one_sub_sq t htpos.ne'
              exact (hq.fun_sub (hasDerivAt_phiCapDeriv ht_lo ht_lt)).hasDerivWithinAt
            · intro t ht
              have ht' : t ∈ Set.Ioo 0 y := by simpa [interior_Icc] using ht
              have ht_lt : t < 1 := lt_trans ht'.2 hy_lt
              have htpos : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht_lt]
              unfold phiCapSecondDeriv
              have hsub : (1 + t ^ 2) / (1 - t ^ 2) ^ 2 - 1 / (1 - t ^ 2) =
                  2 * t ^ 2 / (1 - t ^ 2) ^ 2 := by
                field_simp [htpos.ne']
                ring
              rw [hsub]
              positivity
          have hg20 : g2 0 = 0 := by dsimp [g2]; rw [phiCapDeriv_zero]; norm_num
          have hle2 := hg2_mono ⟨le_rfl, hy0⟩ ⟨hy0, le_rfl⟩ hy0
          dsimp [g2] at hle2
          norm_num [phiCapDeriv_zero] at hle2
          linarith
        have hstep : y / (1 - y ^ 2) ≤ y / (1 - y ^ 2) ^ 2 := by
          have hy0 : 0 ≤ y := hy'.1.le
          have hsq : (1 - y ^ 2) ^ 2 ≤ 1 - y ^ 2 := by nlinarith [sq_nonneg y, hy'.1, hy_lt]
          exact div_le_div_of_nonneg_left hy0 (sq_pos_of_pos hpos) hsq
        linarith
    have hp0 : p 0 = 0 := by dsimp [p]; rw [phiCap_zero]; norm_num
    have hle := hp_mono ⟨le_rfl, hv0⟩ ⟨hv0, le_rfl⟩ hv0
    dsimp [p] at hle
    norm_num [phiCap_zero] at hle
    linarith
  exact ⟨hderiv_lo, hderiv_hi, hphi_lo, hphi_hi⟩

/-- Logarithmic depth penalty `f_n(j) = (1 + log l) / l` where `l = min n (max 1 j)`. -/
noncomputable def logDepthPenalty (n j : ℕ) : ℝ :=
  let l : ℕ := min n (max 1 j)
  (1 + Real.log (l : ℝ)) / (l : ℝ)

lemma logDepthPenalty_pos {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    0 < logDepthPenalty n j := by
  unfold logDepthPenalty
  set l : ℕ := min n (max 1 j)
  have hl_ge1 : 1 ≤ l := le_min hn (le_max_left 1 j)
  have hl_real : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_ge1
  have hlog : 0 ≤ Real.log (l : ℝ) := Real.log_nonneg hl_real
  positivity

/-- Scalar function `x ↦ (1 + log x) / x` is antitone on `[1, ∞)`. -/
lemma one_add_log_div_antitone :
    AntitoneOn (fun x : ℝ => (1 + Real.log x) / x) (Set.Ici 1) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1)
    (f' := fun x => -Real.log x / x ^ 2) ?_ ?_ ?_
  · intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hc : ContinuousAt (fun t : ℝ => (1 + Real.log t) / t) x :=
      ((continuousAt_const.add (Real.continuousAt_log hx_pos.ne')).div continuousAt_id hx_pos.ne')
    exact hc.continuousWithinAt
  · intro x hx
    have hx' : 1 < x := by simpa [interior_Ici] using hx
    have hx_pos : 0 < x := lt_trans zero_lt_one hx'
    have hnum : HasDerivAt (fun t : ℝ => 1 + Real.log t) (1 / x) x := by
      simpa [one_div] using (Real.hasDerivAt_log hx_pos.ne').const_add (1 : ℝ)
    have hdiv : HasDerivAt (fun t : ℝ => (1 + Real.log t) / t) (-Real.log x / x ^ 2) x :=
      (hnum.fun_div (hasDerivAt_id' x) hx_pos.ne').congr_deriv (by field_simp [hx_pos.ne']; ring)
    exact hdiv.hasDerivWithinAt
  · intro x hx
    have hx' : 1 < x := by simpa [interior_Ici] using hx
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx'.le
    have hneg : -Real.log x ≤ 0 := neg_nonpos.mpr hlog
    exact div_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg x)

lemma logDepthPenalty_antitone {n : ℕ} (hn : 1 ≤ n) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    logDepthPenalty n j₂ ≤ logDepthPenalty n j₁ := by
  unfold logDepthPenalty
  set l₁ : ℕ := min n (max 1 j₁)
  set l₂ : ℕ := min n (max 1 j₂)
  have hl₁ : (1 : ℝ) ≤ (l₁ : ℝ) := by
    exact_mod_cast le_min hn (le_max_left 1 j₁)
  have hl₂ : (1 : ℝ) ≤ (l₂ : ℝ) := by
    exact_mod_cast le_min hn (le_max_left 1 j₂)
  have hle_nat : l₁ ≤ l₂ :=
    le_min (min_le_left _ _)
      (le_trans (min_le_right _ _) (max_le (le_max_left _ _) (le_trans hj (le_max_right _ _))))
  have hle : (l₁ : ℝ) ≤ (l₂ : ℝ) := by exact_mod_cast hle_nat
  exact one_add_log_div_antitone hl₁ hl₂ hle

lemma logDepthPenalty_le_one {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    logDepthPenalty n j ≤ 1 := by
  unfold logDepthPenalty
  set l : ℕ := min n (max 1 j)
  have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast le_min hn (le_max_left 1 j)
  have hlog : Real.log (l : ℝ) ≤ (l : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [div_le_one (by positivity)]
  linarith

/-- Integer shared-cap functional `B_n(K) = min_{0 ≤ j ≤ K - d} {f_n(j) + Δ(K - d - j)}`. -/
noncomputable def sharedCapB (K d n : ℕ) (Δ : ℕ → ℝ) : ℝ :=
  ((Finset.range (K - d + 1)).image (fun j => logDepthPenalty n j + Δ (K - d - j))).min'
    (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩)

lemma sharedCapB_le {K d n : ℕ} {Δ : ℕ → ℝ} {j : ℕ} (hj : j ≤ K - d) :
    sharedCapB K d n Δ ≤ logDepthPenalty n j + Δ (K - d - j) := by
  unfold sharedCapB
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

lemma exists_sharedCapB_minimizer (K d n : ℕ) (Δ : ℕ → ℝ) :
    ∃ j ≤ K - d, sharedCapB K d n Δ = logDepthPenalty n j + Δ (K - d - j) := by
  have hne : ((Finset.range (K - d + 1)).image
      (fun j => logDepthPenalty n j + Δ (K - d - j))).Nonempty :=
    Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hmem := Finset.min'_mem _ hne
  obtain ⟨j, hj_range, hj_eq⟩ := Finset.mem_image.mp hmem
  exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_range), by simpa [sharedCapB] using hj_eq.symm⟩

end AnalyticPrimitives

/-! ## Section 2: SC1–SC4 (Shared Hard Cap, Quantile Cut, Inversion, Edit Cone) -/

section SharedCap

noncomputable def sc1Beta : ℝ := 3 / 5
noncomputable def sc1T : ℝ := 2 / 5
noncomputable def sc1Z : ℝ := 4 / 5
noncomputable def sc1W : ℝ := 1 / 1024
noncomputable def sc1X : ℝ := sc1T + sc1W * (sc1Z - sc1T)
noncomputable def sc1U : ℝ := sc1Beta ^ 2 + sc1W * (sc1Z ^ 2 - sc1Beta ^ 2)

noncomputable def sc1Rc : ℝ := sc1W * phiCap sc1Z

noncomputable def readGainSq (β m : ℝ) : ℝ :=
  β ^ 2 + (1 - β ^ 2) ^ 2 * m ^ 2 / (1 - β ^ 2 * m ^ 2)

noncomputable def sc1Chi : ℝ :=
  ((sc1Z - sc1T) * phiCapDeriv sc1Z - phiCap sc1Z) /
    ((sc1Z - sc1T) ^ 2 + sc1Beta ^ 2 - sc1T ^ 2)

noncomputable def sc1Alpha : ℝ :=
  phiCapDeriv sc1Z - 2 * sc1Z * sc1Chi

lemma phiCap_four_fifths_eq :
    phiCap sc1Z = (9 / 5 : ℝ) * Real.log 3 - Real.log 5 := by
  unfold phiCap binEnt sc1Z
  have h1 : (1 + (4 / 5 : ℝ)) / 2 = 9 / 10 := by ring
  have h2 : 1 - (9 / 10 : ℝ) = 1 / 10 := by ring
  rw [h1, h2]
  have hl9 : Real.log (9 / 10 : ℝ) = 2 * Real.log 3 - Real.log 2 - Real.log 5 := by
    have h9 : (9 / 10 : ℝ) = (3 ^ 2 : ℝ) / (2 * 5) := by norm_num
    rw [h9, Real.log_div (by norm_num) (by norm_num), Real.log_pow,
      Real.log_mul (by norm_num) (by norm_num)]
    push_cast
    ring
  have hl1 : Real.log (1 / 10 : ℝ) = -(Real.log 2 + Real.log 5) := by
    have h10 : (1 / 10 : ℝ) = (2 * 5 : ℝ)⁻¹ := by norm_num
    rw [h10, Real.log_inv, Real.log_mul (by norm_num) (by norm_num)]
  rw [hl9, hl1]
  ring

lemma phiCapDeriv_four_fifths_eq :
    phiCapDeriv sc1Z = Real.log 3 := by
  unfold phiCapDeriv sc1Z
  have h9 : (1 + (4 / 5 : ℝ)) / (1 - 4 / 5) = 3 ^ 2 := by norm_num
  rw [h9, Real.log_pow]
  push_cast
  ring

lemma log_two_tight_bounds :
    (0.693147180559945 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 0.693147180559946 := by
  have hb := log_one_plus_div_sub_bounds (r := 1 / 3) (by norm_num) (by norm_num) 15
  have harg : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num
  rw [harg] at hb
  have hnum : (0.693147180559945 : ℝ) ≤
      2 * ∑ j ∈ Finset.range 15, (1 / 3 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  have hden :
      2 * ∑ j ∈ Finset.range 15, (1 / 3 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ) +
        2 * (1 / 3 : ℝ) ^ (2 * 15 + 1) / ((2 * 15 + 1 : ℝ) * (1 - (1 / 3 : ℝ) ^ 2)) ≤
        0.693147180559946 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  exact ⟨le_trans hnum hb.1, le_trans hb.2 hden⟩

lemma log_three_tight_bounds :
    (1.098612288668109 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 1.098612288668111 := by
  have hb := log_one_plus_div_sub_bounds (r := 1 / 5) (by norm_num) (by norm_num) 11
  have harg : (1 + (1 / 5 : ℝ)) / (1 - 1 / 5) = 3 / 2 := by norm_num
  rw [harg] at hb
  have h32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  rw [h32] at hb
  have h2 := log_two_tight_bounds
  have hlo : (0.405465108108164 : ℝ) ≤
      2 * ∑ j ∈ Finset.range 11, (1 / 5 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  have hhi :
      2 * ∑ j ∈ Finset.range 11, (1 / 5 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ) +
        2 * (1 / 5 : ℝ) ^ (2 * 11 + 1) / ((2 * 11 + 1 : ℝ) * (1 - (1 / 5 : ℝ) ^ 2)) ≤
        0.405465108108165 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  exact ⟨by linarith [hb.1, h2.1, hlo], by linarith [hb.2, h2.2, hhi]⟩

lemma log_five_tight_bounds :
    (1.609437912434099 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ 1.609437912434102 := by
  have hb := log_one_plus_div_sub_bounds (r := 1 / 9) (by norm_num) (by norm_num) 8
  have harg : (1 + (1 / 9 : ℝ)) / (1 - 1 / 9) = 5 / 4 := by norm_num
  rw [harg] at hb
  have h54 : Real.log (5 / 4 : ℝ) = Real.log 5 - 2 * Real.log 2 := by
    have h4 : (5 / 4 : ℝ) = 5 / 2 ^ 2 := by norm_num
    rw [h4, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  rw [h54] at hb
  have h2 := log_two_tight_bounds
  have hlo : (0.223143551314209 : ℝ) ≤
      2 * ∑ j ∈ Finset.range 8, (1 / 9 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  have hhi :
      2 * ∑ j ∈ Finset.range 8, (1 / 9 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ) +
        2 * (1 / 9 : ℝ) ^ (2 * 8 + 1) / ((2 * 8 + 1 : ℝ) * (1 - (1 / 9 : ℝ) ^ 2)) ≤
        0.223143551314210 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  exact ⟨by linarith [hb.1, h2.1, hlo], by linarith [hb.2, h2.2, hhi]⟩

/-- **SC1**: Ordered shared-cap protocol exposed contact at `z = 4/5`, positive multipliers,
global convex stop/read support, and strict increment `ε_c > 0` above the unrestricted tangent intercept. -/
theorem sc1_ordered_protocol_exposed_contact :
    (sc1T < sc1X ∧ sc1X < sc1Beta ∧ sc1Beta < sc1Z) ∧
    (sc1Beta ^ 2 < sc1U ∧ sc1U < sc1Z ^ 2) ∧
    ((sc1Beta - sc1T) / (1 - sc1Beta * sc1T) = 5 / 19) ∧
    ((0.00035943770231 : ℝ) ≤ sc1Rc ∧ sc1Rc ≤ 0.00035943770232) ∧
    (0 < sc1Chi ∧ sc1Chi < 2 / 5 ∧ 0 < sc1Alpha ∧
      sc1Chi * (1 - sc1Beta ^ 2) ^ 2 / (1 - sc1Beta ^ 2 * sc1T ^ 2) < 1 / 2) ∧
    (∀ m ∈ Set.Icc (0 : ℝ) 1,
      sc1Rc + sc1Alpha * (m - sc1X) + sc1Chi * (m ^ 2 - sc1U) +
        ((1 - 2 * sc1Chi) / 2) * (m - sc1Z) ^ 2 ≤ phiCap m) ∧
    (∀ m ∈ Set.Icc (0 : ℝ) sc1T,
      sc1Rc + sc1Alpha * (sc1T - sc1X) + sc1Chi * (readGainSq sc1Beta m - sc1U) ≤ phiCap m) ∧
    (∀ x_t ∈ Set.Ioo sc1X sc1Z,
      (x_t - sc1T) * phiCapDeriv x_t = phiCap x_t →
        0 < sc1W * (phiCap sc1Z - (sc1Z - sc1T) * phiCapDeriv x_t)) := by
  have hlog3 := log_three_tight_bounds
  have hlog5 := log_five_tight_bounds
  have hphiZ : phiCap sc1Z = (9 / 5 : ℝ) * Real.log 3 - Real.log 5 := phiCap_four_fifths_eq
  have hdZ : phiCapDeriv sc1Z = Real.log 3 := phiCapDeriv_four_fifths_eq
  have hRc_lo : (0.00035943770231 : ℝ) ≤ sc1Rc := by
    unfold sc1Rc sc1W
    rw [hphiZ]
    linarith [hlog3.1, hlog5.2]
  have hRc_hi : sc1Rc ≤ 0.00035943770232 := by
    unfold sc1Rc sc1W
    rw [hphiZ]
    linarith [hlog3.2, hlog5.1]
  have hChi_eq : sc1Chi = (25 / 9 : ℝ) * Real.log 5 - (35 / 9 : ℝ) * Real.log 3 := by
    unfold sc1Chi
    rw [hdZ, hphiZ]
    dsimp only [sc1Z, sc1T, sc1Beta]
    ring
  have hChi_lo : (0.1982 : ℝ) < sc1Chi := by rw [hChi_eq]; linarith [hlog3.2, hlog5.1]
  have hChi_hi : sc1Chi < 0.1983 := by rw [hChi_eq]; linarith [hlog3.1, hlog5.2]
  have hAlpha_pos : 0 < sc1Alpha := by
    unfold sc1Alpha
    rw [hdZ]
    dsimp only [sc1Z]
    linarith [hlog3.1, hChi_hi]
  have hRead_cond : sc1Chi * (1 - sc1Beta ^ 2) ^ 2 / (1 - sc1Beta ^ 2 * sc1T ^ 2) < 1 / 2 := by
    have hval : (1 - (3 / 5 : ℝ) ^ 2) ^ 2 / (1 - (3 / 5) ^ 2 * (2 / 5) ^ 2) = 256 / 589 := by norm_num
    dsimp only [sc1Beta, sc1T]
    have heq : sc1Chi * (1 - (3 / 5 : ℝ) ^ 2) ^ 2 / (1 - (3 / 5) ^ 2 * (2 / 5) ^ 2) =
        sc1Chi * ((1 - (3 / 5 : ℝ) ^ 2) ^ 2 / (1 - (3 / 5) ^ 2 * (2 / 5) ^ 2)) := by ring
    rw [heq, hval]
    linarith [hChi_hi]
  refine ⟨?_, ?_, ?_, ⟨hRc_lo, hRc_hi⟩, ⟨by linarith, by linarith, hAlpha_pos, hRead_cond⟩, ?_, ?_, ?_⟩
  · dsimp only [sc1T, sc1X, sc1W, sc1Z, sc1Beta]; norm_num
  · dsimp only [sc1Beta, sc1U, sc1W, sc1Z]; norm_num
  · dsimp only [sc1Beta, sc1T]; norm_num
  · intro m hm
    have hq := phiCap_quadratic_lower (z := sc1Z) (m := m)
      (by dsimp only [sc1Z]; norm_num) (by dsimp only [sc1Z]; norm_num)
      (by linarith [hm.1]) hm.2
    have hden0 : (sc1Z - sc1T) ^ 2 + sc1Beta ^ 2 - sc1T ^ 2 ≠ 0 := by
      dsimp only [sc1Z, sc1T, sc1Beta]; norm_num
    have hid : phiCap sc1Z + phiCapDeriv sc1Z * (m - sc1Z) + (1 / 2 : ℝ) * (m - sc1Z) ^ 2 =
        sc1Rc + sc1Alpha * (m - sc1X) + sc1Chi * (m ^ 2 - sc1U) +
          ((1 - 2 * sc1Chi) / 2) * (m - sc1Z) ^ 2 := by
      unfold sc1Rc sc1Alpha sc1Chi sc1X sc1U
      field_simp [hden0]
      dsimp only [sc1Z, sc1T, sc1Beta, sc1W]
      ring
    linarith
  · intro m hm
    have hm1 : m ≤ 1 := by dsimp only [sc1T] at hm; linarith [hm.2]
    have hphi_m : m ^ 2 / 2 ≤ phiCap m := phiCap_ge_sq_div_two (by linarith [hm.1]) hm1
    have hden0 : (sc1Z - sc1T) ^ 2 + sc1Beta ^ 2 - sc1T ^ 2 ≠ 0 := by
      dsimp only [sc1Z, sc1T, sc1Beta]; norm_num
    have h0 : sc1Rc + sc1Alpha * (sc1T - sc1X) + sc1Chi * (sc1Beta ^ 2 - sc1U) = 0 := by
      unfold sc1Rc sc1Alpha sc1Chi sc1X sc1U
      field_simp [hden0]
      ring
    have hden_ge : 1 - sc1Beta ^ 2 * sc1T ^ 2 ≤ 1 - sc1Beta ^ 2 * m ^ 2 := by
      dsimp only [sc1Beta, sc1T] at hm ⊢
      nlinarith [hm.1, hm.2]
    have hden_t : 0 < 1 - sc1Beta ^ 2 * sc1T ^ 2 := by dsimp only [sc1Beta, sc1T]; norm_num
    have hnum_nn : 0 ≤ (1 - sc1Beta ^ 2) ^ 2 * m ^ 2 := by positivity
    have hsub_eq : readGainSq sc1Beta m - sc1Beta ^ 2 =
        (1 - sc1Beta ^ 2) ^ 2 * m ^ 2 / (1 - sc1Beta ^ 2 * m ^ 2) := by
      unfold readGainSq
      ring
    have hgain_le : readGainSq sc1Beta m - sc1Beta ^ 2 ≤
        ((1 - sc1Beta ^ 2) ^ 2 / (1 - sc1Beta ^ 2 * sc1T ^ 2)) * m ^ 2 := by
      rw [hsub_eq, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (sq_nonneg (1 - sc1Beta ^ 2)) hden_t hden_ge) (sq_nonneg m)
    have hmul := mul_le_mul_of_nonneg_left hgain_le (by linarith : 0 ≤ sc1Chi)
    have hrhs : sc1Rc + sc1Alpha * (sc1T - sc1X) + sc1Chi * (readGainSq sc1Beta m - sc1U) ≤
        (sc1Chi * (1 - sc1Beta ^ 2) ^ 2 / (1 - sc1Beta ^ 2 * sc1T ^ 2)) * m ^ 2 := by
      have hsplit : sc1Rc + sc1Alpha * (sc1T - sc1X) + sc1Chi * (readGainSq sc1Beta m - sc1U) =
          (sc1Rc + sc1Alpha * (sc1T - sc1X) + sc1Chi * (sc1Beta ^ 2 - sc1U)) +
            sc1Chi * (readGainSq sc1Beta m - sc1Beta ^ 2) := by ring
      have hid : sc1Chi * ((1 - sc1Beta ^ 2) ^ 2 / (1 - sc1Beta ^ 2 * sc1T ^ 2) * m ^ 2) =
          (sc1Chi * (1 - sc1Beta ^ 2) ^ 2 / (1 - sc1Beta ^ 2 * sc1T ^ 2)) * m ^ 2 := by ring
      rw [hsplit, h0, zero_add]
      linarith [hmul, hid]
    have hquad : (sc1Chi * (1 - sc1Beta ^ 2) ^ 2 / (1 - sc1Beta ^ 2 * sc1T ^ 2)) * m ^ 2 ≤
        m ^ 2 / 2 := by
      have hfrac : sc1Chi * (1 - sc1Beta ^ 2) ^ 2 / (1 - sc1Beta ^ 2 * sc1T ^ 2) ≤ 1 / 2 := hRead_cond.le
      nlinarith [sq_nonneg m, hfrac]
    linarith
  · intro x_t hxt htan
    have hZ1 : sc1Z ≤ 1 := by dsimp only [sc1Z]; norm_num
    have htan_z : (sc1Z - sc1T) * phiCapDeriv x_t < phiCap sc1Z := by
      have hcomb : phiCap x_t + phiCapDeriv x_t * (sc1Z - x_t) +
          (1 / 2 : ℝ) * (sc1Z - x_t) ^ 2 ≤ phiCap sc1Z :=
        phiCap_quadratic_lower (by dsimp only [sc1X, sc1T, sc1W, sc1Z] at hxt; linarith [hxt.1])
          (by dsimp only [sc1Z] at hxt; linarith [hxt.2])
          (by dsimp only [sc1Z]; norm_num) hZ1
      have hsq_pos : 0 < (1 / 2 : ℝ) * (sc1Z - x_t) ^ 2 := by
        have hd : 0 < sc1Z - x_t := sub_pos.mpr hxt.2
        positivity
      have htan' : (sc1Z - sc1T) * phiCapDeriv x_t =
          phiCap x_t + phiCapDeriv x_t * (sc1Z - x_t) := by
        linarith [htan]
      linarith [hcomb, hsq_pos, htan']
    have hw_pos : 0 < sc1W := by dsimp only [sc1W]; norm_num
    exact mul_pos hw_pos (sub_pos.mpr htan_z)

/-- **SC2a**: Premature stop probability lower bound at `H < d` and unconditional short-test
rate floor `Φ(x) > R_c`. -/
theorem sc2a_premature_stop_floor {Ω : Type*} [Fintype Ω] (dist : FinDist Ω)
    (m : Ω → ℝ) (hm : ∀ ω, m ω ∈ Set.Icc (0 : ℝ) 1)
    (capChosen : Ω → Prop) [DecidablePred capChosen]
    (r r_pair t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hr : ∑ ω : Ω, dist.prob ω * phiCap (m ω) ≤ r - r_pair) :
    max 0 ((∑ ω : Ω with capChosen ω, dist.prob ω) - (r - r_pair) / phiCap t) ≤
      ∑ ω : Ω with (capChosen ω ∧ m ω < t), dist.prob ω := by
  have hphi_t_pos : 0 < phiCap t := by
    have hsq := phiCap_bounds ht0.le ht1
    have h0 : 0 < t ^ 2 / 2 := by positivity
    linarith
  have hnonneg : 0 ≤ ∑ ω : Ω with (capChosen ω ∧ m ω < t), dist.prob ω :=
    Finset.sum_nonneg (fun _ _ => dist.nonneg _)
  refine max_le hnonneg ?_
  have hterm : ∀ ω : Ω,
      (if capChosen ω ∧ t ≤ m ω then dist.prob ω * phiCap t else 0) ≤
        dist.prob ω * phiCap (m ω) := by
    intro ω
    split_ifs with h
    · have hmono : phiCap t ≤ phiCap (m ω) :=
        phiCap_strictMonoOn.monotoneOn ⟨ht0.le, ht1.le⟩ (hm ω) h.2
      exact mul_le_mul_of_nonneg_left hmono (dist.nonneg ω)
    · have hge : 0 ≤ phiCap (m ω) := by
        have hsq := phiCap_ge_sq_div_two (by linarith [(hm ω).1]) (hm ω).2
        linarith [sq_nonneg (m ω)]
      exact mul_nonneg (dist.nonneg ω) hge
  have hsum_filter :
      (∑ ω : Ω with (capChosen ω ∧ t ≤ m ω), dist.prob ω) * phiCap t ≤
        ∑ ω : Ω, dist.prob ω * phiCap (m ω) := by
    rw [Finset.sum_mul, Finset.sum_filter]
    exact Finset.sum_le_sum (fun ω _ => hterm ω)
  have hpart :
      (∑ ω : Ω with capChosen ω, dist.prob ω) =
        (∑ ω : Ω with (capChosen ω ∧ m ω < t), dist.prob ω) +
          (∑ ω : Ω with (capChosen ω ∧ t ≤ m ω), dist.prob ω) := by
    classical
    have hsplit := (Finset.sum_filter_add_sum_filter_not
      ((Finset.univ : Finset Ω).filter capChosen) (fun ω => m ω < t) dist.prob).symm
    simp only [Finset.filter_filter] at hsplit
    rw [hsplit]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  have hle_mul :
      ((∑ ω : Ω with capChosen ω, dist.prob ω) -
        (∑ ω : Ω with (capChosen ω ∧ m ω < t), dist.prob ω)) * phiCap t ≤ r - r_pair := by
    have heq : (∑ ω : Ω with capChosen ω, dist.prob ω) -
        (∑ ω : Ω with (capChosen ω ∧ m ω < t), dist.prob ω) =
        ∑ ω : Ω with (capChosen ω ∧ t ≤ m ω), dist.prob ω := by linarith [hpart]
    rw [heq]
    exact le_trans hsum_filter hr
  have hdiv :
      (∑ ω : Ω with capChosen ω, dist.prob ω) -
        (∑ ω : Ω with (capChosen ω ∧ m ω < t), dist.prob ω) ≤ (r - r_pair) / phiCap t :=
    (le_div_iff₀ hphi_t_pos).mpr hle_mul
  linarith

/-- **SC2b**: Common accounting lower bound combining the EQ3 sensor contraction cut
and the AR1K independent-simulation cut. -/
theorem sc2b_short_test_obstruction
    (r r_pair J L_plus ϑ c_s : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hr_pair : 0 ≤ r_pair) (hJ : sc1Rc ≤ J) (hL : 0 ≤ L_plus)
    (hcs_pos : 0 < c_s) (hcs_le : c_s ≤ 1 - 2 * ϑ) (hϑ : 0 ≤ ϑ)
    (hcut1 : J + r_pair / c_s ≤ r)
    (hcut2 : J + r_pair + L_plus / (2 * (n : ℝ)) ≤ r) :
    (1 / 2 : ℝ) * ((J - sc1Rc) + 2 * ϑ * r_pair + L_plus / (2 * (n : ℝ))) ≤
      r - r_pair - sc1Rc := by
  have hinv : 1 + 2 * ϑ ≤ 1 / c_s := by
    rw [le_div_iff₀ hcs_pos]
    nlinarith
  have hb1 : (J - sc1Rc) + 2 * ϑ * r_pair ≤ r - r_pair - sc1Rc := by
    have hmul : (1 + 2 * ϑ) * r_pair ≤ (1 / c_s) * r_pair :=
      mul_le_mul_of_nonneg_right hinv hr_pair
    have hrw : (1 / c_s) * r_pair = r_pair / c_s := by ring
    linarith
  have hb2 : (J - sc1Rc) + L_plus / (2 * (n : ℝ)) ≤ r - r_pair - sc1Rc := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hL_nn : 0 ≤ L_plus / (2 * (n : ℝ)) := by positivity
    linarith
  have hJ_nn : 0 ≤ J - sc1Rc := sub_nonneg.mpr hJ
  linarith

/-- **SC2c**: Integrated SC1 frame-uncertainty charge and finite-distribution quantile cut
`Pr(A ∧ N ≥ j) ≥ γ/2` with `Pr(N > j) < 3γ/2` and nonincreasing risk domination. -/
theorem sc2c_quantile_depth_pilot_price {Ω : Type*} [Fintype Ω] (dist : FinDist Ω)
    (A : Ω → Bool) (N : Ω → ℕ) (K d : ℕ) (_hdK : d ≤ K)
    (γ : ℝ) (hγ : 0 < γ) (hγ_le : 3 * γ ≤ 2)
    (hv : ∑ ω : Ω with A ω = false, dist.prob ω < γ)
    (hA_cap : ∀ ω, A ω = true → N ω ≤ K - d)
    (m af gf bf_sq Δ_rem : Ω → ℝ)
    (hm : ∀ ω, m ω ∈ Set.Icc (0 : ℝ) 1)
    (hmode : ∀ ω,
      (A ω = false ∧ af ω = m ω ∧ gf ω = (m ω) ^ 2) ∨
      (A ω = true ∧ m ω ≤ sc1T ∧ af ω = sc1T ∧ gf ω = readGainSq sc1Beta (m ω)))
    (haf_tgt : sc1X ≤ ∑ ω, dist.prob ω * af ω)
    (hgf_tgt : sc1U + ∑ ω, dist.prob ω * (bf_sq ω * Δ_rem ω) ≤ ∑ ω, dist.prob ω * gf ω)
    (risk : ℕ → ℝ) (hrisk_nn : ∀ k, 0 ≤ risk k)
    (hrisk_anti : ∀ k₁ k₂, k₁ ≤ k₂ → risk k₂ ≤ risk k₁) :
    (sc1Rc + sc1Chi * ∑ ω, dist.prob ω * (bf_sq ω * Δ_rem ω) ≤
      ∑ ω, dist.prob ω * phiCap (m ω)) ∧
    (∃ j ≤ K - d,
      γ / 2 ≤ ∑ ω : Ω with (A ω = true ∧ j ≤ N ω), dist.prob ω ∧
      ∑ ω : Ω with j < N ω, dist.prob ω < 3 * γ / 2 ∧
      (γ / 2) * risk (K - d - j) ≤
        ∑ ω : Ω with A ω = true, dist.prob ω * risk (K - d - N ω)) := by
  classical
  obtain ⟨_, _, _, _, ⟨hchi_pos, hchi_lt, halpha_pos, _⟩, hstop_supp, hread_supp, _⟩ :=
    sc1_ordered_protocol_exposed_contact
  have hpt : ∀ ω : Ω,
      dist.prob ω * (sc1Rc + sc1Alpha * (af ω - sc1X) + sc1Chi * (gf ω - sc1U)) ≤
        dist.prob ω * phiCap (m ω) := by
    intro ω
    refine mul_le_mul_of_nonneg_left ?_ (dist.nonneg ω)
    rcases hmode ω with ⟨_, haf, hgf⟩ | ⟨_, hmT, haf, hgf⟩
    · rw [haf, hgf]
      have hs := hstop_supp (m ω) (hm ω)
      have hrem_nn : 0 ≤ ((1 - 2 * sc1Chi) / 2) * (m ω - sc1Z) ^ 2 := by
        have h12 : 0 ≤ (1 - 2 * sc1Chi) / 2 := by linarith
        exact mul_nonneg h12 (sq_nonneg _)
      linarith
    · rw [haf, hgf]
      exact hread_supp (m ω) ⟨(hm ω).1, hmT⟩
  have hsum_pt := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hpt ω)
  have hlhs_eq :
      ∑ ω : Ω, dist.prob ω * (sc1Rc + sc1Alpha * (af ω - sc1X) + sc1Chi * (gf ω - sc1U)) =
        sc1Rc + sc1Alpha * ((∑ ω, dist.prob ω * af ω) - sc1X) +
          sc1Chi * ((∑ ω, dist.prob ω * gf ω) - sc1U) := by
    have h1 : ∀ ω : Ω,
        dist.prob ω * (sc1Rc + sc1Alpha * (af ω - sc1X) + sc1Chi * (gf ω - sc1U)) =
          dist.prob ω * sc1Rc + sc1Alpha * (dist.prob ω * af ω - dist.prob ω * sc1X) +
            sc1Chi * (dist.prob ω * gf ω - dist.prob ω * sc1U) := fun ω => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
      dist.sum_one]
    ring
  have hframe_bound :
      sc1Rc + sc1Chi * ∑ ω, dist.prob ω * (bf_sq ω * Δ_rem ω) ≤
        ∑ ω, dist.prob ω * phiCap (m ω) := by
    have ha_nn : 0 ≤ sc1Alpha * ((∑ ω, dist.prob ω * af ω) - sc1X) :=
      mul_nonneg halpha_pos.le (sub_nonneg.mpr haf_tgt)
    have hg_le : ∑ ω, dist.prob ω * (bf_sq ω * Δ_rem ω) ≤
        (∑ ω, dist.prob ω * gf ω) - sc1U := by linarith [hgf_tgt]
    have hg_mul := mul_le_mul_of_nonneg_left hg_le hchi_pos.le
    linarith [hsum_pt, hlhs_eq]
  have htotal :
      (∑ ω : Ω with A ω = true, dist.prob ω) + (∑ ω : Ω with A ω = false, dist.prob ω) = 1 := by
    have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Ω)
      (fun ω => A ω = true) dist.prob).symm
    have hconv : (∑ ω : Ω with ¬(A ω = true), dist.prob ω) =
        ∑ ω : Ω with A ω = false, dist.prob ω := by
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext ω
      cases A ω <;> simp
    rw [hconv] at hsp
    linarith [hsp, dist.sum_one]
  let S : Finset ℕ := (Finset.range (K - d + 1)).filter
    (fun j => γ / 2 ≤ ∑ ω : Ω with (A ω = true ∧ j ≤ N ω), dist.prob ω)
  have h0_mem : 0 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.succ_pos _, ?_⟩
    have heq : (∑ ω : Ω with (A ω = true ∧ 0 ≤ N ω), dist.prob ω) =
        ∑ ω : Ω with A ω = true, dist.prob ω := by
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext ω
      simp
    rw [heq]
    linarith
  let j : ℕ := S.max' ⟨0, h0_mem⟩
  have hj_mem : j ∈ S := Finset.max'_mem S ⟨0, h0_mem⟩
  have hj_le : j ≤ K - d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1)
  have hj_mass : γ / 2 ≤ ∑ ω : Ω with (A ω = true ∧ j ≤ N ω), dist.prob ω :=
    (Finset.mem_filter.mp hj_mem).2
  have hj_above_A : ∑ ω : Ω with (A ω = true ∧ j < N ω), dist.prob ω < γ / 2 := by
    rcases eq_or_lt_of_le hj_le with hjeq | hjlt
    · have hempty : (Finset.univ : Finset Ω).filter (fun ω => A ω = true ∧ j < N ω) = ∅ := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and,
          not_lt]
        intro hA
        rw [hjeq]
        exact hA_cap ω hA
      rw [hempty, Finset.sum_empty]
      linarith
    · have hj1_le : j + 1 ≤ K - d := hjlt
      have hj1_not : j + 1 ∉ S := by
        intro hmem
        have hle := Finset.le_max' S (j + 1) hmem
        omega
      have hlt : ∑ ω : Ω with (A ω = true ∧ j + 1 ≤ N ω), dist.prob ω < γ / 2 := by
        by_contra hge
        exact hj1_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj1_le), not_lt.mp hge⟩)
      have heq : (∑ ω : Ω with (A ω = true ∧ j < N ω), dist.prob ω) =
          ∑ ω : Ω with (A ω = true ∧ j + 1 ≤ N ω), dist.prob ω := by
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> rintro ⟨hA, hlt⟩ <;> exact ⟨hA, by omega⟩
      rw [heq]
      exact hlt
  have hj_above : ∑ ω : Ω with j < N ω, dist.prob ω < 3 * γ / 2 := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not
      ((Finset.univ : Finset Ω).filter (fun ω => j < N ω)) (fun ω => A ω = true) dist.prob).symm
    have h1 : ∑ ω ∈ ((Finset.univ : Finset Ω).filter (fun ω => j < N ω)).filter (fun ω => A ω = true),
        dist.prob ω = ∑ ω : Ω with (A ω = true ∧ j < N ω), dist.prob ω := by
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext ω
      simp [and_comm]
    have h2 : ∑ ω ∈ ((Finset.univ : Finset Ω).filter (fun ω => j < N ω)).filter (fun ω => ¬(A ω = true)),
        dist.prob ω ≤ ∑ ω : Ω with A ω = false, dist.prob ω := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => dist.nonneg _)
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      cases hA : A ω <;> simp_all
    linarith [hsplit, h1, h2, hj_above_A, hv]
  have hrisk_bound :
      (γ / 2) * risk (K - d - j) ≤
        ∑ ω : Ω with A ω = true, dist.prob ω * risk (K - d - N ω) := by
    have hsub1 :
        ∑ ω : Ω with (A ω = true ∧ j ≤ N ω), dist.prob ω * risk (K - d - N ω) ≤
          ∑ ω : Ω with A ω = true, dist.prob ω * risk (K - d - N ω) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ =>
        mul_nonneg (dist.nonneg ω) (hrisk_nn _))
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      exact hω.1
    have hsub2 :
        (∑ ω : Ω with (A ω = true ∧ j ≤ N ω), dist.prob ω) * risk (K - d - j) ≤
          ∑ ω : Ω with (A ω = true ∧ j ≤ N ω), dist.prob ω * risk (K - d - N ω) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun ω hω => ?_)
      have hjN : j ≤ N ω := (Finset.mem_filter.mp hω).2.2
      have hk : K - d - N ω ≤ K - d - j := Nat.sub_le_sub_left hjN (K - d)
      exact mul_le_mul_of_nonneg_left (hrisk_anti _ _ hk) (dist.nonneg ω)
    have hsub3 : (γ / 2) * risk (K - d - j) ≤
        (∑ ω : Ω with (A ω = true ∧ j ≤ N ω), dist.prob ω) * risk (K - d - j) :=
      mul_le_mul_of_nonneg_right hj_mass (hrisk_nn _)
    linarith
  exact ⟨hframe_bound, j, hj_le, hj_mass, hj_above, hrisk_bound⟩

private lemma sc2_part1_lower {Ω : Type*} [Fintype Ω] (dist : FinDist Ω)
    (A : Ω → Bool) (N : Ω → ℕ) (K H d n : ℕ) (hn : 1 ≤ n) (hdK : d ≤ K) (_hdH : d ≤ H)
    (Δ : ℕ → ℝ) (hΔ_nn : ∀ k, 0 ≤ Δ k) (hΔ_le1 : ∀ k, Δ k ≤ 1)
    (hΔ_anti : ∀ k₁ k₂, k₁ ≤ k₂ → Δ k₂ ≤ Δ k₁)
    (r r_pair J L_plus ϑ c_s γ c_gam : ℝ)
    (hr_pair : 0 ≤ r_pair) (hϑ : 0 ≤ ϑ) (hϑ_le1 : ϑ ≤ 1)
    (hcs_pos : 0 < c_s) (hcs_le : c_s ≤ 1 - 2 * ϑ)
    (hL_nn : 0 ≤ L_plus)
    (hγ : 0 < γ) (hγ_le : 3 * γ ≤ 2) (hc_gam : 0 < c_gam)
    (hγ_gap : sc1Rc < γ * phiCap sc1T)
    (m af gf bf_sq : Ω → ℝ)
    (hm : ∀ ω, m ω ∈ Set.Icc (0 : ℝ) 1)
    (hJ_def : J = ∑ ω, dist.prob ω * phiCap (m ω))
    (hmode : ∀ ω,
      (A ω = false ∧ af ω = m ω ∧ gf ω = (m ω) ^ 2) ∨
      (A ω = true ∧ m ω ≤ sc1T ∧ af ω = sc1T ∧ gf ω = readGainSq sc1Beta (m ω)))
    (hbf_floor : ∀ ω, A ω = true → (5 / 19 : ℝ) ^ 2 ≤ bf_sq ω)
    (hA_cap : ∀ ω, A ω = true → N ω ≤ K - d)
    (haf_tgt : sc1X ≤ ∑ ω, dist.prob ω * af ω)
    (hgf_tgt : sc1U + ∑ ω, dist.prob ω * (if A ω = true then bf_sq ω * Δ (K - d - N ω) else 0) ≤
      ∑ ω, dist.prob ω * gf ω)
    (hcut1 : J + r_pair / c_s ≤ r)
    (hcut2 : J + r_pair + L_plus / (2 * (n : ℝ)) ≤ r)
    (har1k_trunc : ∀ j ≤ K - d, ∑ ω : Ω with j < N ω, dist.prob ω < 3 * γ / 2 →
      c_gam * logDepthPenalty n j ≤ L_plus / (2 * (n : ℝ))) :
    let c_low : ℝ := min ((γ * phiCap sc1T - sc1Rc) / 3)
      ((1 / 2) * min (2 * r_pair) (min c_gam (sc1Chi * (5 / 19) ^ 2 * (γ / 2))))
    0 ≤ c_low ∧ c_low * (ϑ + sharedCapB K d n Δ) ≤ r - r_pair - sc1Rc := by
  obtain ⟨⟨hT_lt_X, _, _⟩, _, _, _, ⟨hchi_pos, hchi_lt, halpha_pos, _⟩, hstop_supp, hread_supp, _⟩ :=
    sc1_ordered_protocol_exposed_contact
  have hJ_ge_Rc : sc1Rc ≤ J := by
    have hpt : ∀ ω : Ω,
        dist.prob ω * (sc1Rc + sc1Alpha * (af ω - sc1X) + sc1Chi * (gf ω - sc1U)) ≤
          dist.prob ω * phiCap (m ω) := by
      intro ω
      refine mul_le_mul_of_nonneg_left ?_ (dist.nonneg ω)
      rcases hmode ω with ⟨_, haf, hgf⟩ | ⟨_, hmT, haf, hgf⟩
      · rw [haf, hgf]
        have hs := hstop_supp (m ω) (hm ω)
        have hrem : 0 ≤ ((1 - 2 * sc1Chi) / 2) * (m ω - sc1Z) ^ 2 := by
          have : 0 ≤ (1 - 2 * sc1Chi) / 2 := by linarith
          exact mul_nonneg this (sq_nonneg _)
        linarith
      · rw [haf, hgf]
        exact hread_supp (m ω) ⟨(hm ω).1, hmT⟩
    have hsum := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hpt ω)
    have hid : ∑ ω : Ω, dist.prob ω * (sc1Rc + sc1Alpha * (af ω - sc1X) + sc1Chi * (gf ω - sc1U)) =
        sc1Rc + sc1Alpha * ((∑ ω, dist.prob ω * af ω) - sc1X) +
          sc1Chi * ((∑ ω, dist.prob ω * gf ω) - sc1U) := by
      have h1 : ∀ ω : Ω,
          dist.prob ω * (sc1Rc + sc1Alpha * (af ω - sc1X) + sc1Chi * (gf ω - sc1U)) =
            dist.prob ω * sc1Rc + sc1Alpha * (dist.prob ω * af ω - dist.prob ω * sc1X) +
              sc1Chi * (dist.prob ω * gf ω - dist.prob ω * sc1U) := fun ω => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul, dist.sum_one, one_mul]
    have ha_nn : 0 ≤ sc1Alpha * ((∑ ω, dist.prob ω * af ω) - sc1X) :=
      mul_nonneg halpha_pos.le (sub_nonneg.mpr haf_tgt)
    have hg_nn : 0 ≤ sc1Chi * ((∑ ω, dist.prob ω * gf ω) - sc1U) := by
      have hrem_nn : 0 ≤ ∑ ω, dist.prob ω * (if A ω = true then bf_sq ω * Δ (K - d - N ω) else 0) := by
        refine Finset.sum_nonneg (fun ω _ => mul_nonneg (dist.nonneg ω) ?_)
        split_ifs with hA
        · exact mul_nonneg (le_trans (by norm_num) (hbf_floor ω hA)) (hΔ_nn _)
        · exact le_rfl
      exact mul_nonneg hchi_pos.le (by linarith)
    linarith [hsum, hid, hJ_def]
  have hB_le : sharedCapB K d n Δ ≤ 2 := by
    have h0 := sharedCapB_le (K := K) (d := d) (n := n) (Δ := Δ) (j := 0) (Nat.zero_le _)
    have hf0 := logDepthPenalty_le_one hn 0
    have hd0 := hΔ_le1 (K - d - 0)
    linarith
  have hB_nn : 0 ≤ sharedCapB K d n Δ := by
    obtain ⟨j0, _, hj0⟩ := exists_sharedCapB_minimizer K d n Δ
    rw [hj0]
    exact add_nonneg (logDepthPenalty_pos hn j0).le (hΔ_nn _)
  set c_low : ℝ := min ((γ * phiCap sc1T - sc1Rc) / 3)
    ((1 / 2) * min (2 * r_pair) (min c_gam (sc1Chi * (5 / 19) ^ 2 * (γ / 2))))
  have hc_low_nn : 0 ≤ c_low := by
    refine le_min (by linarith) ?_
    refine mul_nonneg (by norm_num) (le_min (by linarith) (le_min hc_gam.le ?_))
    positivity
  have hlower : c_low * (ϑ + sharedCapB K d n Δ) ≤ r - r_pair - sc1Rc := by
    have hcb := sc2b_short_test_obstruction r r_pair J L_plus ϑ c_s n hn hr_pair hJ_ge_Rc
      hL_nn hcs_pos hcs_le hϑ hcut1 hcut2
    set v : ℝ := ∑ ω : Ω with A ω = false, dist.prob ω
    by_cases hv : v < γ
    · let Δ_rem : Ω → ℝ := fun ω => if A ω = true then Δ (K - d - N ω) else 0
      let risk : ℕ → ℝ := fun k => Δ k
      have hsc2c := sc2c_quantile_depth_pilot_price dist A N K d hdK γ hγ hγ_le hv hA_cap
        m af gf bf_sq Δ_rem hm hmode haf_tgt
        (by simpa [Δ_rem] using hgf_tgt) risk hΔ_nn hΔ_anti
      obtain ⟨j, hj_le, _hj_mass, hj_above, hrisk_dom⟩ := hsc2c.2
      have har := har1k_trunc j hj_le hj_above
      have hbf_sum :
          (5 / 19 : ℝ) ^ 2 * ((γ / 2) * Δ (K - d - j)) ≤
            ∑ ω, dist.prob ω * (bf_sq ω * Δ_rem ω) := by
        have hpt1 : ∀ ω : Ω,
            (if A ω = true then (5 / 19 : ℝ) ^ 2 * (dist.prob ω * Δ (K - d - N ω)) else 0) ≤
              dist.prob ω * (bf_sq ω * Δ_rem ω) := by
          intro ω
          dsimp [Δ_rem]
          split_ifs with hA
          · have h1 : (5 / 19 : ℝ) ^ 2 ≤ bf_sq ω := hbf_floor ω hA
            have h2 : (5 / 19 : ℝ) ^ 2 * Δ (K - d - N ω) ≤ bf_sq ω * Δ (K - d - N ω) :=
              mul_le_mul_of_nonneg_right h1 (hΔ_nn _)
            nlinarith [dist.nonneg ω]
          · simp
        have hsum1 := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hpt1 ω)
        rw [← Finset.sum_filter] at hsum1
        have hfactor :
            ∑ ω : Ω with A ω = true, (5 / 19 : ℝ) ^ 2 * (dist.prob ω * Δ (K - d - N ω)) =
              (5 / 19 : ℝ) ^ 2 * ∑ ω : Ω with A ω = true, dist.prob ω * Δ (K - d - N ω) := by
          rw [Finset.mul_sum]
        rw [hfactor] at hsum1
        have hmul := mul_le_mul_of_nonneg_left hrisk_dom (by positivity : (0 : ℝ) ≤ (5 / 19 : ℝ) ^ 2)
        exact le_trans hmul hsum1
      have hJ_frame : sc1Chi * ((5 / 19 : ℝ) ^ 2 * (γ / 2)) * Δ (K - d - j) ≤ J - sc1Rc := by
        have hmul := mul_le_mul_of_nonneg_left hbf_sum hchi_pos.le
        linarith [hsc2c.1, hJ_def]
      have hB_j : sharedCapB K d n Δ ≤ logDepthPenalty n j + Δ (K - d - j) := sharedCapB_le hj_le
      have hc1 : c_low ≤ (1 / 2) * (2 * r_pair) :=
        le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
      have hc2 : c_low ≤ (1 / 2) * c_gam :=
        le_trans (min_le_right _ _)
          (mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_left _ _)) (by norm_num))
      have hc3 : c_low ≤ (1 / 2) * (sc1Chi * (5 / 19) ^ 2 * (γ / 2)) :=
        le_trans (min_le_right _ _)
          (mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_right _ _)) (by norm_num))
      have ht1 : c_low * ϑ ≤ (1 / 2) * (2 * ϑ * r_pair) := by
        have hmul := mul_le_mul_of_nonneg_right hc1 hϑ
        linarith
      have ht2 : c_low * logDepthPenalty n j ≤ (1 / 2) * (L_plus / (2 * (n : ℝ))) := by
        have hmul := mul_le_mul_of_nonneg_right hc2 (logDepthPenalty_pos hn j).le
        linarith
      have ht3 : c_low * Δ (K - d - j) ≤ (1 / 2) * (J - sc1Rc) := by
        have hmul := mul_le_mul_of_nonneg_right hc3 (hΔ_nn (K - d - j))
        linarith
      have hsum_c : c_low * (ϑ + sharedCapB K d n Δ) ≤ c_low * (ϑ + logDepthPenalty n j + Δ (K - d - j)) :=
        mul_le_mul_of_nonneg_left (by linarith) hc_low_nn
      linarith
    · have hv_ge : γ ≤ v := le_of_not_gt hv
      have hv_pos : 0 < v := lt_of_lt_of_le hγ hv_ge
      have htotal :
          (∑ ω : Ω with A ω = true, dist.prob ω) + v = 1 := by
        have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Ω)
          (fun ω => A ω = true) dist.prob).symm
        have hconv : (∑ ω : Ω with ¬(A ω = true), dist.prob ω) = v := by
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext ω
          cases A ω <;> simp
        rw [hconv] at hsp
        linarith [hsp, dist.sum_one]
      have haf_split :
          ∑ ω, dist.prob ω * af ω ≤ (1 - v) * sc1T + ∑ ω : Ω with A ω = false, dist.prob ω * m ω := by
        have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Ω)
          (fun ω => A ω = true) (fun ω => dist.prob ω * af ω)).symm
        have hA_part : ∑ ω : Ω with A ω = true, dist.prob ω * af ω = (1 - v) * sc1T := by
          have h1 : ∑ ω : Ω with A ω = true, dist.prob ω * af ω =
              ∑ ω : Ω with A ω = true, dist.prob ω * sc1T := by
            refine Finset.sum_congr rfl (fun ω hω => ?_)
            have hAt : A ω = true := (Finset.mem_filter.mp hω).2
            rcases hmode ω with ⟨hAf, _⟩ | ⟨_, _, haf, _⟩
            · simp [hAt] at hAf
            · rw [haf]
          rw [h1, ← Finset.sum_mul]
          have hmassA : ∑ ω : Ω with A ω = true, dist.prob ω = 1 - v := by linarith
          rw [hmassA]
        have hAc_part : ∑ ω : Ω with ¬(A ω = true), dist.prob ω * af ω =
            ∑ ω : Ω with A ω = false, dist.prob ω * m ω := by
          have hfilt : (Finset.univ : Finset Ω).filter (fun ω => ¬(A ω = true)) =
              (Finset.univ : Finset Ω).filter (fun ω => A ω = false) := by
            ext ω
            cases A ω <;> simp
          rw [hfilt]
          refine Finset.sum_congr rfl (fun ω hω => ?_)
          have hAf : A ω = false := (Finset.mem_filter.mp hω).2
          rcases hmode ω with ⟨_, haf, _⟩ | ⟨hAt, _⟩
          · rw [haf]
          · simp [hAf] at hAt
        linarith [hsp, hA_part, hAc_part]
      have hm_Ac : v * sc1T ≤ ∑ ω : Ω with A ω = false, dist.prob ω * m ω := by
        have hgap : sc1T < sc1X := hT_lt_X
        have hv1 : v ≤ 1 := by
          have hnn : 0 ≤ ∑ ω : Ω with A ω = true, dist.prob ω :=
            Finset.sum_nonneg (fun _ _ => dist.nonneg _)
          linarith
        nlinarith [haf_tgt, haf_split]
      have hjensen : v * phiCap sc1T ≤ ∑ ω : Ω with A ω = false, dist.prob ω * phiCap (m ω) := by
        let SAc := (Finset.univ : Finset Ω).filter (fun ω => A ω = false)
        have hw_nn : ∀ ω ∈ SAc, 0 ≤ dist.prob ω / v := fun ω _ =>
          div_nonneg (dist.nonneg ω) hv_pos.le
        have hw_sum : ∑ ω ∈ SAc, dist.prob ω / v = 1 := by
          have hdiv_v : ∑ ω ∈ SAc, dist.prob ω / v = (∑ ω ∈ SAc, dist.prob ω) / v := by
            simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
          rw [hdiv_v]
          exact div_self hv_pos.ne'
        have hm_mem : ∀ ω ∈ SAc, m ω ∈ Set.Icc (-1 : ℝ) 1 := fun ω _ =>
          ⟨by linarith [(hm ω).1], (hm ω).2⟩
        have hjen := jensen_finset phiCap_convexOn SAc (fun ω => dist.prob ω / v) m hw_nn hw_sum hm_mem
        have hmean_ge : sc1T ≤ ∑ ω ∈ SAc, (dist.prob ω / v) * m ω := by
          have hpt : ∀ ω, (dist.prob ω / v) * m ω = (dist.prob ω * m ω) * v⁻¹ := fun ω => by ring
          have hrw : ∑ ω ∈ SAc, (dist.prob ω / v) * m ω =
              (∑ ω ∈ SAc, dist.prob ω * m ω) / v := by
            simp_rw [hpt, ← Finset.sum_mul, ← div_eq_mul_inv]
          rw [hrw, le_div_iff₀ hv_pos]
          linarith [hm_Ac]
        have hmean_le : ∑ ω ∈ SAc, (dist.prob ω / v) * m ω ≤ 1 := by
          calc ∑ ω ∈ SAc, (dist.prob ω / v) * m ω
              ≤ ∑ ω ∈ SAc, (dist.prob ω / v) * 1 :=
                Finset.sum_le_sum (fun ω hω => mul_le_mul_of_nonneg_left (hm ω).2 (hw_nn ω hω))
            _ = 1 := by simp_rw [mul_one]; exact hw_sum
        have hphi_mono : phiCap sc1T ≤ phiCap (∑ ω ∈ SAc, (dist.prob ω / v) * m ω) :=
          phiCap_strictMonoOn.monotoneOn (by unfold sc1T; norm_num)
            ⟨by linarith [hmean_ge, show (0 : ℝ) ≤ sc1T by unfold sc1T; norm_num], hmean_le⟩ hmean_ge
        have hpt2 : ∀ ω, (dist.prob ω / v) * phiCap (m ω) =
            (dist.prob ω * phiCap (m ω)) * v⁻¹ := fun ω => by ring
        have hrhs : ∑ ω ∈ SAc, (dist.prob ω / v) * phiCap (m ω) =
            (∑ ω ∈ SAc, dist.prob ω * phiCap (m ω)) / v := by
          simp_rw [hpt2, ← Finset.sum_mul, ← div_eq_mul_inv]
        rw [hrhs] at hjen
        have hdiv : phiCap sc1T ≤ (∑ ω ∈ SAc, dist.prob ω * phiCap (m ω)) / v := le_trans hphi_mono hjen
        rw [le_div_iff₀ hv_pos] at hdiv
        linarith [hdiv]
      have hJ_ge_Ac : v * phiCap sc1T ≤ J := by
        have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Ω)
          (fun ω => A ω = false) (fun ω => dist.prob ω * phiCap (m ω))).symm
        have hnn : 0 ≤ ∑ ω : Ω with ¬(A ω = false), dist.prob ω * phiCap (m ω) := by
          refine Finset.sum_nonneg (fun ω _ => mul_nonneg (dist.nonneg ω) ?_)
          have hsq := phiCap_ge_sq_div_two (by linarith [(hm ω).1]) (hm ω).2
          linarith [sq_nonneg (m ω)]
        linarith [hsp, hJ_def, hjensen, hnn]
      have hphiT_nn : 0 ≤ phiCap sc1T := by
        have hsq := phiCap_ge_sq_div_two (x := sc1T) (by unfold sc1T; norm_num) (by unfold sc1T; norm_num)
        linarith [sq_nonneg sc1T]
      have hJ_gamma : γ * phiCap sc1T ≤ J :=
        le_trans (mul_le_mul_of_nonneg_right hv_ge hphiT_nn) hJ_ge_Ac
      have hs_gap : γ * phiCap sc1T - sc1Rc ≤ r - r_pair - sc1Rc := by
        have hr1 : J + r_pair ≤ r := by
          have hcs_le1 : c_s ≤ 1 := by linarith
          have hmul : r_pair * c_s ≤ r_pair * 1 := mul_le_mul_of_nonneg_left hcs_le1 hr_pair
          have : r_pair ≤ r_pair / c_s := (le_div_iff₀ hcs_pos).mpr (by linarith)
          linarith [hcut1, this]
        linarith [hJ_gamma, hr1]
      have hc0 : c_low ≤ (γ * phiCap sc1T - sc1Rc) / 3 := min_le_left _ _
      have hsum3 : ϑ + sharedCapB K d n Δ ≤ 3 := by linarith [hϑ_le1, hB_le]
      have hmul := mul_le_mul hc0 hsum3 (add_nonneg hϑ hB_nn) (by linarith [hγ_gap])
      have h3eq : ((γ * phiCap sc1T - sc1Rc) / 3) * 3 = γ * phiCap sc1T - sc1Rc := by ring
      linarith [hmul, h3eq, hs_gap]
  exact ⟨hc_low_nn, hlower⟩

private lemma sc2_part2_upper (K d : ℕ) (Δ : ℕ → ℝ) (hΔ_nn : ∀ k, 0 ≤ Δ k) :
    ∀ P ≤ K - d, Δ P ≤ 1 / 64 →
      let w' := sc1W + sc1U * Δ P / ((1 - Δ P) * (sc1Z ^ 2 - sc1Beta ^ 2))
      sc1W ≤ w' ∧ w' ≤ 1 ∧
      sc1X ≤ (1 - w') * sc1T + w' * sc1Z ∧
      (1 - Δ P) * ((1 - w') * sc1Beta ^ 2 + w' * sc1Z ^ 2) = sc1U ∧
      w' * phiCap sc1Z - sc1Rc ≤ 2 * Δ P := by
  intro P _hPK hΔP
  dsimp only
  have h1mΔ : 63 / 64 ≤ 1 - Δ P := by linarith
  have h1mΔ_pos : 0 < 1 - Δ P := by linarith
  have hgap_pos : (0 : ℝ) < sc1Z ^ 2 - sc1Beta ^ 2 := by unfold sc1Z sc1Beta; norm_num
  have hden_pos : 0 < (1 - Δ P) * (sc1Z ^ 2 - sc1Beta ^ 2) := mul_pos h1mΔ_pos hgap_pos
  have hU_nn : 0 ≤ sc1U := by unfold sc1U sc1Beta sc1Z sc1W; norm_num
  have hw_ge : sc1W ≤ sc1W + sc1U * Δ P / ((1 - Δ P) * (sc1Z ^ 2 - sc1Beta ^ 2)) := by
    have hq : 0 ≤ sc1U * Δ P / ((1 - Δ P) * (sc1Z ^ 2 - sc1Beta ^ 2)) :=
      div_nonneg (mul_nonneg hU_nn (hΔ_nn P)) hden_pos.le
    linarith
  have hden_ge : (63 / 64 : ℝ) * (sc1Z ^ 2 - sc1Beta ^ 2) ≤ (1 - Δ P) * (sc1Z ^ 2 - sc1Beta ^ 2) :=
    mul_le_mul_of_nonneg_right h1mΔ hgap_pos.le
  have hw_le1 : sc1W + sc1U * Δ P / ((1 - Δ P) * (sc1Z ^ 2 - sc1Beta ^ 2)) ≤ 1 := by
    have hnum_le : sc1U * Δ P ≤ sc1U * (1 / 64) := mul_le_mul_of_nonneg_left hΔP hU_nn
    have hdiv_le : sc1U * Δ P / ((1 - Δ P) * (sc1Z ^ 2 - sc1Beta ^ 2)) ≤
        (sc1U * (1 / 64)) / ((63 / 64) * (sc1Z ^ 2 - sc1Beta ^ 2)) :=
      div_le_div₀ (mul_nonneg hU_nn (by norm_num)) hnum_le (by positivity) hden_ge
    unfold sc1U at hdiv_le ⊢
    unfold sc1W sc1Beta sc1Z at hdiv_le ⊢
    norm_num at hdiv_le
    linarith
  have hrel : sc1X ≤ (1 - (sc1W + sc1U * Δ P / ((1 - Δ P) * (sc1Z ^ 2 - sc1Beta ^ 2)))) * sc1T +
      (sc1W + sc1U * Δ P / ((1 - Δ P) * (sc1Z ^ 2 - sc1Beta ^ 2))) * sc1Z := by
    have h0 : (1 - sc1W) * sc1T + sc1W * sc1Z = sc1X := by unfold sc1X; ring
    have hzt : 0 ≤ sc1Z - sc1T := by unfold sc1Z sc1T; norm_num
    set w' : ℝ := sc1W + sc1U * Δ P / ((1 - Δ P) * (sc1Z ^ 2 - sc1Beta ^ 2))
    have hdiff : (1 - w') * sc1T + w' * sc1Z - ((1 - sc1W) * sc1T + sc1W * sc1Z) =
        (w' - sc1W) * (sc1Z - sc1T) := by ring
    have hmul : 0 ≤ (w' - sc1W) * (sc1Z - sc1T) := mul_nonneg (by linarith [hw_ge]) hzt
    linarith
  have hgain : (1 - Δ P) * ((1 - (sc1W + sc1U * Δ P / ((1 - Δ P) * (sc1Z ^ 2 - sc1Beta ^ 2)))) *
      sc1Beta ^ 2 + (sc1W + sc1U * Δ P / ((1 - Δ P) * (sc1Z ^ 2 - sc1Beta ^ 2))) * sc1Z ^ 2) = sc1U := by
    field_simp [h1mΔ_pos.ne', hgap_pos.ne']
    unfold sc1U
    ring
  have hrate : (sc1W + sc1U * Δ P / ((1 - Δ P) * (sc1Z ^ 2 - sc1Beta ^ 2))) * phiCap sc1Z - sc1Rc ≤
      2 * Δ P := by
    have hdiff : (sc1W + sc1U * Δ P / ((1 - Δ P) * (sc1Z ^ 2 - sc1Beta ^ 2))) * phiCap sc1Z - sc1Rc =
        (sc1U * phiCap sc1Z / ((1 - Δ P) * (sc1Z ^ 2 - sc1Beta ^ 2))) * Δ P := by
      unfold sc1Rc
      ring
    have hphiZ_le : phiCap sc1Z < 0.37 := by
      have hl3 := log_three_tight_bounds
      have hl5 := log_five_tight_bounds
      rw [phiCap_four_fifths_eq]
      linarith
    have hcoeff_le : sc1U * phiCap sc1Z / ((1 - Δ P) * (sc1Z ^ 2 - sc1Beta ^ 2)) ≤ 2 := by
      rw [div_le_iff₀ hden_pos]
      have h1 : sc1U * phiCap sc1Z ≤ sc1U * 0.37 := mul_le_mul_of_nonneg_left hphiZ_le.le hU_nn
      have hnum : sc1U * 0.37 ≤ 2 * ((63 / 64 : ℝ) * (sc1Z ^ 2 - sc1Beta ^ 2)) := by
        unfold sc1U sc1Beta sc1Z sc1W; norm_num
      linarith [h1, hnum, hden_ge]
    rw [hdiff]
    exact mul_le_mul_of_nonneg_right hcoeff_le (hΔ_nn P)
  exact ⟨hw_ge, hw_le1, hrel, hgain, hrate⟩

/-- **SC2**: Main shared-cap quantile theorem combining the `K, H ≥ d` lower bound via common
accounting + quantile truncation and the achievable weighted stop/read upper construction. -/
theorem sc2_shared_cap_quantile_theorem {Ω : Type*} [Fintype Ω] (dist : FinDist Ω)
    (A : Ω → Bool) (N : Ω → ℕ) (K H d n : ℕ) (hn : 1 ≤ n) (hdK : d ≤ K) (_hdH : d ≤ H)
    (Δ : ℕ → ℝ) (hΔ_nn : ∀ k, 0 ≤ Δ k) (hΔ_le1 : ∀ k, Δ k ≤ 1)
    (hΔ_anti : ∀ k₁ k₂, k₁ ≤ k₂ → Δ k₂ ≤ Δ k₁)
    (r r_pair J L_plus ϑ c_s γ c_gam : ℝ)
    (hr_pair : 0 ≤ r_pair) (hϑ : 0 ≤ ϑ) (hϑ_le1 : ϑ ≤ 1)
    (hcs_pos : 0 < c_s) (hcs_le : c_s ≤ 1 - 2 * ϑ)
    (hL_nn : 0 ≤ L_plus)
    (hγ : 0 < γ) (hγ_le : 3 * γ ≤ 2) (hc_gam : 0 < c_gam)
    (hγ_gap : sc1Rc < γ * phiCap sc1T)
    (m af gf bf_sq : Ω → ℝ)
    (hm : ∀ ω, m ω ∈ Set.Icc (0 : ℝ) 1)
    (hJ_def : J = ∑ ω, dist.prob ω * phiCap (m ω))
    (hmode : ∀ ω,
      (A ω = false ∧ af ω = m ω ∧ gf ω = (m ω) ^ 2) ∨
      (A ω = true ∧ m ω ≤ sc1T ∧ af ω = sc1T ∧ gf ω = readGainSq sc1Beta (m ω)))
    (hbf_floor : ∀ ω, A ω = true → (5 / 19 : ℝ) ^ 2 ≤ bf_sq ω)
    (hA_cap : ∀ ω, A ω = true → N ω ≤ K - d)
    (haf_tgt : sc1X ≤ ∑ ω, dist.prob ω * af ω)
    (hgf_tgt : sc1U + ∑ ω, dist.prob ω * (if A ω = true then bf_sq ω * Δ (K - d - N ω) else 0) ≤
      ∑ ω, dist.prob ω * gf ω)
    (hcut1 : J + r_pair / c_s ≤ r)
    (hcut2 : J + r_pair + L_plus / (2 * (n : ℝ)) ≤ r)
    (har1k_trunc : ∀ j ≤ K - d, ∑ ω : Ω with j < N ω, dist.prob ω < 3 * γ / 2 →
      c_gam * logDepthPenalty n j ≤ L_plus / (2 * (n : ℝ))) :
    let c_low : ℝ := min ((γ * phiCap sc1T - sc1Rc) / 3)
      ((1 / 2) * min (2 * r_pair) (min c_gam (sc1Chi * (5 / 19) ^ 2 * (γ / 2))))
    (0 ≤ c_low ∧ c_low * (ϑ + sharedCapB K d n Δ) ≤ r - r_pair - sc1Rc) ∧
    (∀ P ≤ K - d, Δ P ≤ 1 / 64 →
      let w' := sc1W + sc1U * Δ P / ((1 - Δ P) * (sc1Z ^ 2 - sc1Beta ^ 2))
      sc1W ≤ w' ∧ w' ≤ 1 ∧
      sc1X ≤ (1 - w') * sc1T + w' * sc1Z ∧
      (1 - Δ P) * ((1 - w') * sc1Beta ^ 2 + w' * sc1Z ^ 2) = sc1U ∧
      w' * phiCap sc1Z - sc1Rc ≤ 2 * Δ P) :=
  ⟨sc2_part1_lower dist A N K H d n hn hdK _hdH Δ hΔ_nn hΔ_le1 hΔ_anti r r_pair J L_plus
      ϑ c_s γ c_gam hr_pair hϑ hϑ_le1 hcs_pos hcs_le hL_nn hγ hγ_le hc_gam hγ_gap m af gf bf_sq
      hm hJ_def hmode hbf_floor hA_cap haf_tgt hgf_tgt hcut1 hcut2 har1k_trunc,
    sc2_part2_upper K d Δ hΔ_nn⟩

private lemma sc3_part1_nec :
    ∀ (C s : ℝ) (K d n P_nec : ℕ) (Δ : ℕ → ℝ),
      1 ≤ C → 0 < s → s ≤ 1 / (4 * C ^ 2) → 1 ≤ n → d ≤ K →
      (∀ k, 0 ≤ Δ k) → (∀ k₁ k₂, k₁ ≤ k₂ → Δ k₂ ≤ Δ k₁) →
      (∀ k, k < P_nec → C * s < Δ k) →
      ∀ ϑ : ℝ, 0 ≤ ϑ → ϑ + sharedCapB K d n Δ ≤ C * s →
        ϑ ≤ C * s ∧
        (1 / (2 * C)) * (s⁻¹ * Real.log (1 / s)) ≤ (n : ℝ) ∧
        (d : ℝ) + (1 / (2 * C)) * (s⁻¹ * Real.log (1 / s)) + (P_nec : ℝ) ≤ (K : ℝ) := by
  intro C s K d n P_nec Δ hC hs0 hs_ub hn hdK hΔ_nn _hΔ_anti hP_nec ϑ hϑ hB_le
  obtain ⟨j, hj_le, hj_eq⟩ := exists_sharedCapB_minimizer K d n Δ
  have hlog_le : logDepthPenalty n j ≤ C * s := by
    have := hΔ_nn (K - d - j)
    linarith
  have hΔ_le : Δ (K - d - j) ≤ C * s := by
    have := (logDepthPenalty_pos hn j).le
    linarith
  have hϑ_le : ϑ ≤ C * s := by
    have := (logDepthPenalty_pos hn j).le
    have := hΔ_nn (K - d - j)
    linarith
  set l : ℕ := min n (max 1 j)
  have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast le_min hn (le_max_left 1 j)
  have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
  have hlogl_nn : 0 ≤ Real.log (l : ℝ) := Real.log_nonneg hl_ge1
  have hl_ge_inv : 1 / (C * s) ≤ (l : ℝ) := by
    have h1 : 1 / (l : ℝ) ≤ (1 + Real.log (l : ℝ)) / (l : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hl_pos.le
    have h2 : (1 + Real.log (l : ℝ)) / (l : ℝ) ≤ C * s := hlog_le
    have h3 : 1 / (l : ℝ) ≤ C * s := le_trans h1 h2
    rw [div_le_iff₀ hl_pos] at h3
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hs_lt1 : s < 1 := by
    have h4 : s * (4 * C ^ 2) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 4 * C ^ 2)).mp hs_ub
    have : 1 ≤ 4 * C ^ 2 := by nlinarith
    nlinarith
  have hinv_s_pos : 0 < 1 / s := one_div_pos.mpr hs0
  have hsqrt_le : Real.sqrt (1 / s) ≤ 1 / (C * s) := by
    have hsq : 1 / s ≤ (1 / (C * s)) ^ 2 := by
      have h4 : s * (4 * C ^ 2) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 4 * C ^ 2)).mp hs_ub
      have h1cs : C ^ 2 * s ≤ 1 := by nlinarith
      have hdiv : 1 / s ≤ 1 / (C ^ 2 * s ^ 2) := by
        rw [div_le_div_iff₀ hs0 (by positivity)]
        nlinarith
      have hid : (1 / (C * s)) ^ 2 = 1 / (C ^ 2 * s ^ 2) := by ring
      rw [hid]
      exact hdiv
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have hl_ge_sqrt : Real.sqrt (1 / s) ≤ (l : ℝ) := le_trans hsqrt_le hl_ge_inv
  have hsqrt_pos : 0 < Real.sqrt (1 / s) := Real.sqrt_pos.mpr hinv_s_pos
  have hlog_sqrt : (1 / 2 : ℝ) * Real.log (1 / s) = Real.log (Real.sqrt (1 / s)) := by
    have hsq : (Real.sqrt (1 / s)) ^ 2 = 1 / s := Real.sq_sqrt hinv_s_pos.le
    calc (1 / 2 : ℝ) * Real.log (1 / s)
        = (1 / 2 : ℝ) * Real.log ((Real.sqrt (1 / s)) ^ 2) := by rw [hsq]
      _ = (1 / 2 : ℝ) * (2 * Real.log (Real.sqrt (1 / s))) := by rw [Real.log_pow]; push_cast; ring
      _ = Real.log (Real.sqrt (1 / s)) := by ring
  have hlog_ge : (1 / 2 : ℝ) * Real.log (1 / s) ≤ Real.log (l : ℝ) := by
    rw [hlog_sqrt]
    exact (Real.log_le_log_iff hsqrt_pos hl_pos).mpr hl_ge_sqrt
  have hl_ge_ks : (1 / (2 * C)) * (s⁻¹ * Real.log (1 / s)) ≤ (l : ℝ) := by
    have h1 : ((1 / 2 : ℝ) * Real.log (1 / s)) / (l : ℝ) ≤ C * s := by
      have hnum : (1 / 2 : ℝ) * Real.log (1 / s) ≤ 1 + Real.log (l : ℝ) := by linarith
      exact le_trans (div_le_div_of_nonneg_right hnum hl_pos.le) hlog_le
    rw [div_le_iff₀ hl_pos] at h1
    have h2 : (1 / (2 * C)) * (s⁻¹ * Real.log (1 / s)) * (C * s) =
        (1 / 2 : ℝ) * Real.log (1 / s) := by
      field_simp [hs0.ne', (by linarith : C ≠ 0)]
    exact le_of_mul_le_mul_left
      (by linarith : (C * s) * ((1 / (2 * C)) * (s⁻¹ * Real.log (1 / s))) ≤ (C * s) * (l : ℝ))
      (mul_pos (by linarith) hs0)
  have hl_le_n : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast min_le_left n (max 1 j)
  have hn_ge : (1 / (2 * C)) * (s⁻¹ * Real.log (1 / s)) ≤ (n : ℝ) := le_trans hl_ge_ks hl_le_n
  have hj_ge_l : (l : ℝ) ≤ max (1 : ℝ) (j : ℝ) := by
    have hnat : l ≤ max 1 j := min_le_right n (max 1 j)
    have hcast : (l : ℝ) ≤ ((max 1 j : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_max] using hcast
  have hj_ge_ks : (1 / (2 * C)) * (s⁻¹ * Real.log (1 / s)) ≤ (j : ℝ) := by
    have hks_gt1 : 1 < (1 / (2 * C)) * (s⁻¹ * Real.log (1 / s)) := by
      have h4p : s * (4 * C ^ 2) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 4 * C ^ 2)).mp hs_ub
      have h4 : 4 * C ^ 2 ≤ 1 / s := (le_div_iff₀ hs0).mpr (by linarith)
      have hlog4 : 1 < Real.log (1 / s) := by
        have h4_le : (4 : ℝ) ≤ 1 / s := by nlinarith [hC, h4]
        have : Real.log 4 ≤ Real.log (1 / s) :=
          (Real.log_le_log_iff (by norm_num) hinv_s_pos).mpr h4_le
        have hl2 := log_two_tight_bounds.1
        have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          have : (4 : ℝ) = 2 ^ 2 := by norm_num
          rw [this, Real.log_pow]; push_cast; ring
        linarith
      have h1s : 4 * C ^ 2 ≤ s⁻¹ := by simpa [one_div] using h4
      have h2C : 0 < 1 / (2 * C) := by positivity
      have hleft : (1 / (2 * C)) * (4 * C ^ 2) ≤ (1 / (2 * C)) * s⁻¹ :=
        mul_le_mul_of_nonneg_left h1s h2C.le
      have h2C_ge2 : 2 * C = (1 / (2 * C)) * (4 * C ^ 2) := by
        field_simp [(by linarith : C ≠ 0)]
        ring
      have hgt : 1 < (1 / (2 * C)) * (4 * C ^ 2) := by linarith [h2C_ge2, hC]
      nlinarith
    rcases le_max_iff.mp (le_trans hl_ge_ks hj_ge_l) with h1 | hj'
    · linarith
    · exact hj'
  have hP_le : P_nec ≤ K - d - j := by
    by_contra hle
    have hlt : K - d - j < P_nec := lt_of_not_ge hle
    have := hP_nec (K - d - j) hlt
    linarith
  have hK_eq : (d : ℝ) + (j : ℝ) + (K - d - j : ℕ) ≤ (K : ℝ) := by
    have : d + j + (K - d - j) ≤ K := by omega
    exact_mod_cast this
  have hP_real : (P_nec : ℝ) ≤ (K - d - j : ℕ) := by exact_mod_cast hP_le
  exact ⟨hϑ_le, hn_ge, by linarith⟩

private lemma sc3_part2_suf :
    ∀ (c₂ s : ℝ) (K d n P_suf : ℕ) (Δ : ℕ → ℝ) (ϑ : ℝ),
      0 < c₂ → c₂ ≤ 1 → 0 < s → s ≤ 1 / 4 →
      0 ≤ ϑ → ϑ ≤ c₂ * s →
      (∀ k, 0 ≤ Δ k) → (∀ k₁ k₂, k₁ ≤ k₂ → Δ k₂ ≤ Δ k₁) →
      Δ P_suf ≤ c₂ * s →
      let C₂ : ℝ := 16 / c₂ ^ 2
      C₂ * (s⁻¹ * Real.log (1 / s)) ≤ (n : ℝ) →
      d + Nat.ceil (C₂ * (s⁻¹ * Real.log (1 / s))) + P_suf ≤ K →
      ϑ + sharedCapB K d n Δ ≤ 3 * c₂ * s := by
  intro c₂ s K d n P_suf Δ ϑ hc₂0 hc₂1 hs0 hs_ub _hϑ0 hϑ_le _hΔ_nn hΔ_anti hΔ_suf C₂ hn_ge hK_ge
  set ks : ℝ := s⁻¹ * Real.log (1 / s)
  have hinv_s_pos : 0 < 1 / s := one_div_pos.mpr hs0
  have hlog_inv : Real.log 4 ≤ Real.log (1 / s) := by
    have h1 : (4 : ℝ) ≤ 1 / s := (le_div_iff₀ hs0).mpr (by linarith)
    exact (Real.log_le_log_iff (by norm_num) hinv_s_pos).mpr h1
  have hlog4_gt1 : 1 < Real.log 4 := by
    have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; push_cast; ring
    linarith [log_two_tight_bounds.1]
  have hlog_gt1 : 1 < Real.log (1 / s) := lt_of_lt_of_le hlog4_gt1 hlog_inv
  have hks_pos : 0 < ks := mul_pos (inv_pos.mpr hs0) (by linarith)
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  have hM_ge1 : 1 ≤ C₂ * ks := by
    have hC₂_ge16 : 16 ≤ C₂ := by
      dsimp [C₂]
      have hsq : c₂ ^ 2 ≤ 1 := by nlinarith
      rw [le_div_iff₀ (sq_pos_of_pos hc₂0)]
      linarith
    have hks_ge4 : 4 ≤ ks := by
      dsimp [ks]
      have hs_inv : 4 ≤ s⁻¹ := by rw [← one_div]; exact (le_div_iff₀ hs0).mpr (by linarith)
      have hm1 : 4 * 1 ≤ s⁻¹ * Real.log (1 / s) := mul_le_mul hs_inv hlog_gt1.le zero_le_one (by positivity)
      linarith
    have hm2 : 16 * 4 ≤ C₂ * ks := mul_le_mul hC₂_ge16 hks_ge4 (by norm_num) (by positivity)
    linarith
  let j : ℕ := Nat.ceil (C₂ * ks)
  have hj_ge : C₂ * ks ≤ (j : ℝ) := Nat.le_ceil _
  have hj_le_Kd : j ≤ K - d := by omega
  have hP_le_rem : P_suf ≤ K - d - j := by omega
  have hΔ_rem : Δ (K - d - j) ≤ c₂ * s := le_trans (hΔ_anti _ _ hP_le_rem) hΔ_suf
  have hl_ge : C₂ * ks ≤ ((min n (max 1 j) : ℕ) : ℝ) := by
    have hj_max : C₂ * ks ≤ ((max 1 j : ℕ) : ℝ) := by
      have : j ≤ max 1 j := le_max_right 1 j
      exact le_trans hj_ge (by exact_mod_cast this)
    rw [Nat.cast_min]
    exact le_min hn_ge hj_max
  have hpen_le : logDepthPenalty n j ≤ (1 + Real.log (C₂ * ks)) / (C₂ * ks) := by
    unfold logDepthPenalty
    exact one_add_log_div_antitone hM_ge1 (le_trans hM_ge1 hl_ge) hl_ge
  have hlog_C2 : Real.log C₂ ≤ 8 / c₂ := by
    have hC₂_eq : C₂ = (4 / c₂) ^ 2 := by dsimp [C₂]; ring
    rw [hC₂_eq, Real.log_pow]
    push_cast
    have h4_le := Real.log_le_sub_one_of_pos (by positivity : 0 < 4 / c₂)
    have hmul_eq : 2 * (4 / c₂ - 1) = 8 / c₂ - 2 := by ring
    linarith
  have hlog_log : Real.log (Real.log (1 / s)) ≤ Real.log (1 / s) - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  have hlog_M : 1 + Real.log (C₂ * ks) =
      1 + Real.log C₂ + Real.log s⁻¹ + Real.log (Real.log (1 / s)) := by
    dsimp [ks]
    rw [Real.log_mul hC₂_pos.ne' hks_pos.ne', Real.log_mul (inv_pos.mpr hs0).ne' (by linarith)]
    ring
  have hs_inv_eq : Real.log s⁻¹ = Real.log (1 / s) := by rw [one_div]
  have hnum_le : 1 + Real.log (C₂ * ks) ≤ 8 / c₂ + 2 * Real.log (1 / s) := by
    rw [hlog_M, hs_inv_eq]
    linarith
  have hden_eq : (C₂ * ks) * (c₂ * s) = (16 / c₂) * Real.log (1 / s) := by
    dsimp [C₂, ks]
    field_simp [hc₂0.ne', hs0.ne']
  have h8_le : 8 / c₂ ≤ (8 / c₂) * Real.log (1 / s) :=
    le_mul_of_one_le_right (by positivity) hlog_gt1.le
  have h2_le : 2 * Real.log (1 / s) ≤ (8 / c₂) * Real.log (1 / s) := by
    have h28 : 2 ≤ 8 / c₂ := by rw [le_div_iff₀ hc₂0]; linarith
    exact mul_le_mul_of_nonneg_right h28 (by linarith)
  have hprod_le : 1 + Real.log (C₂ * ks) ≤ (C₂ * ks) * (c₂ * s) := by
    have h16 : (8 / c₂) * Real.log (1 / s) + (8 / c₂) * Real.log (1 / s) =
        (16 / c₂) * Real.log (1 / s) := by ring
    linarith [hnum_le, h8_le, h2_le, hden_eq, h16]
  have hpen_c2 : logDepthPenalty n j ≤ c₂ * s := by
    have hM_pos : 0 < C₂ * ks := by positivity
    rw [mul_comm (C₂ * ks) (c₂ * s)] at hprod_le
    have hdiv : (1 + Real.log (C₂ * ks)) / (C₂ * ks) ≤ c₂ * s :=
      (div_le_iff₀ hM_pos).mpr hprod_le
    exact le_trans hpen_le hdiv
  have hB_le : sharedCapB K d n Δ ≤ c₂ * s + c₂ * s := by
    have := sharedCapB_le (K := K) (d := d) (n := n) (Δ := Δ) hj_le_Kd
    linarith
  linarith

/-- **SC3**: Additive inversion between excess rate `s` and `(H ≥ d, ϑ ≤ O(s), n ≥ c₁ s⁻¹ log(1/s),
K ≥ d + c₁ s⁻¹ log(1/s) + P_g(O(s)))` (necessary and sufficient up to comparison constants). -/
theorem sc3_inverted_cap_additive_panel :
    (∀ (C s : ℝ) (K d n P_nec : ℕ) (Δ : ℕ → ℝ),
      1 ≤ C → 0 < s → s ≤ 1 / (4 * C ^ 2) → 1 ≤ n → d ≤ K →
      (∀ k, 0 ≤ Δ k) → (∀ k₁ k₂, k₁ ≤ k₂ → Δ k₂ ≤ Δ k₁) →
      (∀ k, k < P_nec → C * s < Δ k) →
      ∀ ϑ : ℝ, 0 ≤ ϑ → ϑ + sharedCapB K d n Δ ≤ C * s →
        ϑ ≤ C * s ∧
        (1 / (2 * C)) * (s⁻¹ * Real.log (1 / s)) ≤ (n : ℝ) ∧
        (d : ℝ) + (1 / (2 * C)) * (s⁻¹ * Real.log (1 / s)) + (P_nec : ℝ) ≤ (K : ℝ)) ∧
    (∀ (c₂ s : ℝ) (K d n P_suf : ℕ) (Δ : ℕ → ℝ) (ϑ : ℝ),
      0 < c₂ → c₂ ≤ 1 → 0 < s → s ≤ 1 / 4 →
      0 ≤ ϑ → ϑ ≤ c₂ * s →
      (∀ k, 0 ≤ Δ k) → (∀ k₁ k₂, k₁ ≤ k₂ → Δ k₂ ≤ Δ k₁) →
      Δ P_suf ≤ c₂ * s →
      let C₂ : ℝ := 16 / c₂ ^ 2
      C₂ * (s⁻¹ * Real.log (1 / s)) ≤ (n : ℝ) →
      d + Nat.ceil (C₂ * (s⁻¹ * Real.log (1 / s))) + P_suf ≤ K →
      ϑ + sharedCapB K d n Δ ≤ 3 * c₂ * s) :=
  ⟨sc3_part1_nec, sc3_part2_suf⟩

/-- **SC3a**: Pointwise clipped-loss vs frame-MMSE inequality `b^2 (1 - v^2) + (bv - λ)_+^2 ≥ (b - λ)_+^2`,
integrated radius-loss floor, and strict infeasibility below `1 - √(1 - u)`. -/
theorem sc3a_pilot_count_inversion :
    (∀ b v lam : ℝ, 0 ≤ b → b ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ lam →
      (max 0 (b - lam)) ^ 2 ≤ b ^ 2 * (1 - v ^ 2) + (max 0 (b * v - lam)) ^ 2) ∧
    (∀ {Ω : Type*} [Fintype Ω] (dist : FinDist Ω)
      (bf V Δ_rem : Ω → ℝ) (lam : ℝ),
      (∀ ω, bf ω ∈ Set.Icc (0 : ℝ) 1) →
      (∀ ω, V ω ∈ Set.Icc (0 : ℝ) 1) →
      0 ≤ lam →
      (∀ ω, 1 - (V ω) ^ 2 ≤ Δ_rem ω) →
      ∑ ω, dist.prob ω * (max 0 (bf ω - lam)) ^ 2 ≤
        ∑ ω, dist.prob ω * ((bf ω) ^ 2 * Δ_rem ω + (max 0 (bf ω * V ω - lam)) ^ 2)) ∧
    (∀ lam u : ℝ, 0 ≤ lam → lam ≤ 1 → 2 * lam - lam ^ 2 < u →
      ∀ b : ℝ, 0 ≤ b → b ≤ 1 → clippedQuadGain lam b < u) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b v lam hb0 hb1 hv0 hv1 hlam
    rcases le_or_gt b lam with hbl | hlb
    · rw [max_eq_left (sub_nonpos.mpr hbl)]
      have h1 : 0 ≤ b ^ 2 * (1 - v ^ 2) := mul_nonneg (sq_nonneg _) (by nlinarith)
      have h2 : 0 ≤ (max 0 (b * v - lam)) ^ 2 := sq_nonneg _
      linarith
    · rw [max_eq_right (sub_pos.mpr hlb).le]
      rcases le_or_gt (b * v) lam with hbv | hvb
      · rw [max_eq_left (sub_nonpos.mpr hbv), zero_pow (by norm_num), add_zero]
        have h1 : b - lam ≤ b * (1 - v) := by nlinarith
        have h2 : (b - lam) ^ 2 ≤ b ^ 2 * (1 - v) ^ 2 := by
          have hs := mul_self_le_mul_self (sub_pos.mpr hlb).le h1
          nlinarith
        have h3 : (1 - v) ^ 2 ≤ 1 - v ^ 2 := by nlinarith
        nlinarith [sq_nonneg b]
      · rw [max_eq_right (sub_pos.mpr hvb).le]
        have hid : b ^ 2 * (1 - v ^ 2) + (b * v - lam) ^ 2 - (b - lam) ^ 2 =
            2 * b * lam * (1 - v) := by ring
        have hnn : 0 ≤ 2 * b * lam * (1 - v) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hb0) hlam) (by linarith)
        linarith
  · intro Ω _ dist bf V Δ_rem lam hbf hV hlam hΔ_le
    refine Finset.sum_le_sum (fun ω _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (dist.nonneg ω)
    have hpt : (max 0 (bf ω - lam)) ^ 2 ≤
        (bf ω) ^ 2 * (1 - (V ω) ^ 2) + (max 0 (bf ω * V ω - lam)) ^ 2 := by
      rcases le_or_gt (bf ω) lam with hbl | hlb
      · rw [max_eq_left (sub_nonpos.mpr hbl)]
        have h1 : 0 ≤ (bf ω) ^ 2 * (1 - (V ω) ^ 2) :=
          mul_nonneg (sq_nonneg _) (by nlinarith [(hV ω).1, (hV ω).2])
        have h2 : 0 ≤ (max 0 (bf ω * V ω - lam)) ^ 2 := sq_nonneg _
        linarith
      · rw [max_eq_right (sub_pos.mpr hlb).le]
        rcases le_or_gt (bf ω * V ω) lam with hbv | hvb
        · rw [max_eq_left (sub_nonpos.mpr hbv), zero_pow (by norm_num), add_zero]
          have h1 : bf ω - lam ≤ bf ω * (1 - V ω) := by nlinarith [(hbf ω).1, (hV ω).1]
          have h2 : (bf ω - lam) ^ 2 ≤ (bf ω) ^ 2 * (1 - V ω) ^ 2 := by
            have hs := mul_self_le_mul_self (sub_pos.mpr hlb).le h1
            nlinarith
          have h3 : (1 - V ω) ^ 2 ≤ 1 - (V ω) ^ 2 := by nlinarith [(hV ω).1, (hV ω).2]
          nlinarith [sq_nonneg (bf ω)]
        · rw [max_eq_right (sub_pos.mpr hvb).le]
          have hid : (bf ω) ^ 2 * (1 - (V ω) ^ 2) + (bf ω * V ω - lam) ^ 2 - (bf ω - lam) ^ 2 =
              2 * bf ω * lam * (1 - V ω) := by ring
          have hnn : 0 ≤ 2 * bf ω * lam * (1 - V ω) :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hbf ω).1) hlam) (by linarith [(hV ω).2])
          linarith
    have hmono : (bf ω) ^ 2 * (1 - (V ω) ^ 2) ≤ (bf ω) ^ 2 * Δ_rem ω :=
      mul_le_mul_of_nonneg_left (hΔ_le ω) (sq_nonneg _)
    linarith
  · intro lam u hlam _hlam1 hgap b hb0 _hb1
    unfold clippedQuadGain
    rw [abs_of_nonneg hb0]
    rcases le_or_gt b lam with hbl | hlb
    · rw [max_eq_left (sub_nonpos.mpr hbl), zero_pow (by norm_num), sub_zero]
      have hsq : b ^ 2 ≤ lam ^ 2 := by nlinarith
      have hlam_sq : lam ^ 2 ≤ 2 * lam - lam ^ 2 := by nlinarith
      linarith
    · rw [max_eq_right (sub_pos.mpr hlb).le]
      have hid : b ^ 2 - (b - lam) ^ 2 = 2 * lam * b - lam ^ 2 := by ring
      rw [hid]
      nlinarith

/-- **SC4**: Scoped four-way scaling order with changing edit cone `λ` in the ordered
single-archive protocol (without claiming optimal general comparison constants). -/
theorem sc4_four_way_scaling_edit_cone :
    (∀ z m lam : ℝ, (max 0 (z - lam)) ^ 2 ≤ 2 * ((m - z) ^ 2 + (max 0 (m - lam)) ^ 2)) ∧
    (∀ {Ω : Type*} [Fintype Ω] (dist : FinDist Ω)
      (A : Ω → Bool) (m af gf : Ω → ℝ) (lam : ℝ),
      (∀ ω, m ω ∈ Set.Icc (0 : ℝ) 1) →
      (∀ ω,
        (A ω = false ∧ af ω = m ω ∧ gf ω = (m ω) ^ 2) ∨
        (A ω = true ∧ m ω ≤ sc1T ∧ af ω = sc1T ∧ gf ω = readGainSq sc1Beta (m ω))) →
      (sc1X ≤ ∑ ω, dist.prob ω * af ω) →
      (sc1U + ∑ ω, dist.prob ω * (if A ω = false then (max 0 (m ω - lam)) ^ 2 else 0) ≤
        ∑ ω, dist.prob ω * gf ω) →
      let b₀ : ℝ := (1 - 2 * sc1Chi) / 2
      (sc1W / 3) * min b₀ sc1Chi * (max 0 (sc1Z - lam)) ^ 2 ≤
        (∑ ω, dist.prob ω * phiCap (m ω)) - sc1Rc) ∧
    (∀ (Δ_P lam : ℝ), 0 ≤ Δ_P → 0 ≤ lam → lam ≤ 1 →
      let h_lam := (max 0 (sc1Z - lam)) ^ 2
      let w'' := sc1W + (Δ_P + h_lam) / (sc1Z ^ 2 - sc1Beta ^ 2)
      Δ_P + h_lam ≤ 1 / 4 →
      (sc1W ≤ w'' ∧ w'' < 1) ∧
      sc1X ≤ (1 - w'') * sc1T + w'' * sc1Z ∧
      (1 - w'') * sc1Beta ^ 2 + w'' * sc1Z ^ 2 - (Δ_P + h_lam) = sc1U ∧
      (∀ b ∈ ({sc1Beta, sc1Z} : Set ℝ),
        (1 - Δ_P) * clippedQuadLoss lam b + Δ_P * clippedQuadLoss lam 0 ≤
          1 - b ^ 2 + Δ_P + h_lam) ∧
      w'' * phiCap sc1Z - sc1Rc ≤ 2 * (Δ_P + h_lam)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z m lam
    rcases le_or_gt z lam with hzl | hlz
    · rw [max_eq_left (sub_nonpos.mpr hzl), zero_pow (by norm_num)]
      positivity
    · rw [max_eq_right (sub_pos.mpr hlz).le]
      rcases le_or_gt m lam with hml | hlm
      · rw [max_eq_left (sub_nonpos.mpr hml)]
        nlinarith
      · rw [max_eq_right (sub_pos.mpr hlm).le]
        nlinarith [sq_nonneg ((z - m) - (m - lam))]
  · intro Ω _ dist A m af gf lam hm hmode haf_tgt hgf_tgt
    dsimp only
    obtain ⟨_, _, _, _, ⟨hchi_pos, hchi_lt, halpha_pos, _⟩, hstop_supp, hread_supp, _⟩ :=
      sc1_ordered_protocol_exposed_contact
    set b₀ : ℝ := (1 - 2 * sc1Chi) / 2
    have hb₀_pos : 0 < b₀ := by dsimp [b₀]; linarith
    have hpt : ∀ ω : Ω,
        dist.prob ω * (sc1Rc + sc1Alpha * (af ω - sc1X) + sc1Chi * (gf ω - sc1U) +
          (if A ω = false then b₀ * (m ω - sc1Z) ^ 2 else 0)) ≤
          dist.prob ω * phiCap (m ω) := by
      intro ω
      refine mul_le_mul_of_nonneg_left ?_ (dist.nonneg ω)
      rcases hmode ω with ⟨hAf, haf, hgf⟩ | ⟨hAt, hmT, haf, hgf⟩
      · have hif : (if A ω = false then b₀ * (m ω - sc1Z) ^ 2 else 0) = b₀ * (m ω - sc1Z) ^ 2 := by
          rw [hAf]; rfl
        rw [hif, haf, hgf]; exact hstop_supp (m ω) (hm ω)
      · have hif : (if A ω = false then b₀ * (m ω - sc1Z) ^ 2 else 0) = 0 := by
          rw [hAt]; rfl
        rw [hif, add_zero, haf, hgf]; exact hread_supp (m ω) ⟨(hm ω).1, hmT⟩
    have hsum_pt := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hpt ω)
    have hlhs_eq :
        ∑ ω : Ω, dist.prob ω * (sc1Rc + sc1Alpha * (af ω - sc1X) + sc1Chi * (gf ω - sc1U) +
            (if A ω = false then b₀ * (m ω - sc1Z) ^ 2 else 0)) =
          sc1Rc + sc1Alpha * ((∑ ω, dist.prob ω * af ω) - sc1X) +
            sc1Chi * ((∑ ω, dist.prob ω * gf ω) - sc1U) +
            ∑ ω : Ω with A ω = false, dist.prob ω * (b₀ * (m ω - sc1Z) ^ 2) := by
      have h1 : ∀ ω : Ω,
          dist.prob ω * (sc1Rc + sc1Alpha * (af ω - sc1X) + sc1Chi * (gf ω - sc1U) +
              (if A ω = false then b₀ * (m ω - sc1Z) ^ 2 else 0)) =
            dist.prob ω * sc1Rc + sc1Alpha * (dist.prob ω * af ω - dist.prob ω * sc1X) +
              sc1Chi * (dist.prob ω * gf ω - dist.prob ω * sc1U) +
              (if A ω = false then dist.prob ω * (b₀ * (m ω - sc1Z) ^ 2) else 0) := by
        intro ω
        split_ifs <;> ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul, dist.sum_one, one_mul]
      have hfilt : (∑ ω : Ω, if A ω = false then dist.prob ω * (b₀ * (m ω - sc1Z) ^ 2) else 0) =
          ∑ ω : Ω with A ω = false, dist.prob ω * (b₀ * (m ω - sc1Z) ^ 2) := by
        rw [Finset.sum_filter]
      rw [hfilt]
    have ha_nn : 0 ≤ sc1Alpha * ((∑ ω, dist.prob ω * af ω) - sc1X) :=
      mul_nonneg halpha_pos.le (sub_nonneg.mpr haf_tgt)
    have hg_part :
        sc1Chi * ∑ ω : Ω with A ω = false, dist.prob ω * (max 0 (m ω - lam)) ^ 2 ≤
          sc1Chi * ((∑ ω, dist.prob ω * gf ω) - sc1U) := by
      have hrw : ∑ ω : Ω with A ω = false, dist.prob ω * (max 0 (m ω - lam)) ^ 2 =
          ∑ ω : Ω, dist.prob ω * (if A ω = false then (max 0 (m ω - lam)) ^ 2 else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun ω _ => ?_)
        split_ifs <;> ring
      rw [hrw]
      exact mul_le_mul_of_nonneg_left (by linarith) hchi_pos.le
    have hcomb_sum :
        (min b₀ sc1Chi / 2) * (∑ ω : Ω with A ω = false, dist.prob ω) * (max 0 (sc1Z - lam)) ^ 2 ≤
          (∑ ω : Ω with A ω = false, dist.prob ω * (b₀ * (m ω - sc1Z) ^ 2)) +
            sc1Chi * ∑ ω : Ω with A ω = false, dist.prob ω * (max 0 (m ω - lam)) ^ 2 := by
      have hterm : ∀ ω ∈ (Finset.univ : Finset Ω).filter (fun ω => A ω = false),
          dist.prob ω * ((min b₀ sc1Chi / 2) * (max 0 (sc1Z - lam)) ^ 2) ≤
            dist.prob ω * (b₀ * (m ω - sc1Z) ^ 2) +
              sc1Chi * (dist.prob ω * (max 0 (m ω - lam)) ^ 2) := by
        intro ω _
        have htri : (max 0 (sc1Z - lam)) ^ 2 ≤ 2 * ((m ω - sc1Z) ^ 2 + (max 0 (m ω - lam)) ^ 2) := by
          rcases le_or_gt sc1Z lam with hzl | hlz
          · rw [max_eq_left (sub_nonpos.mpr hzl), zero_pow (by norm_num)]
            positivity
          · rw [max_eq_right (sub_pos.mpr hlz).le]
            rcases le_or_gt (m ω) lam with hml | hlm
            · rw [max_eq_left (sub_nonpos.mpr hml)]; nlinarith
            · rw [max_eq_right (sub_pos.mpr hlm).le]; nlinarith [sq_nonneg ((sc1Z - m ω) - (m ω - lam))]
        have hmin1 : min b₀ sc1Chi ≤ b₀ := min_le_left _ _
        have hmin2 : min b₀ sc1Chi ≤ sc1Chi := min_le_right _ _
        have hm_pos : 0 ≤ min b₀ sc1Chi := le_min hb₀_pos.le hchi_pos.le
        have h1 : (min b₀ sc1Chi / 2) * (max 0 (sc1Z - lam)) ^ 2 ≤
            min b₀ sc1Chi * ((m ω - sc1Z) ^ 2 + (max 0 (m ω - lam)) ^ 2) := by
          have hmul := mul_le_mul_of_nonneg_left htri (div_nonneg hm_pos (by norm_num : (0 : ℝ) ≤ 2))
          linarith
        have h2 : min b₀ sc1Chi * (m ω - sc1Z) ^ 2 ≤ b₀ * (m ω - sc1Z) ^ 2 :=
          mul_le_mul_of_nonneg_right hmin1 (sq_nonneg _)
        have h3 : min b₀ sc1Chi * (max 0 (m ω - lam)) ^ 2 ≤ sc1Chi * (max 0 (m ω - lam)) ^ 2 :=
          mul_le_mul_of_nonneg_right hmin2 (sq_nonneg _)
        have hstep : (min b₀ sc1Chi / 2) * (max 0 (sc1Z - lam)) ^ 2 ≤
            b₀ * (m ω - sc1Z) ^ 2 + sc1Chi * (max 0 (m ω - lam)) ^ 2 := by
          linarith [h1, h2, h3]
        have hm := mul_le_mul_of_nonneg_left hstep (dist.nonneg ω)
        linarith
      have hs := Finset.sum_le_sum hterm
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
      have hmin_eq : (min b₀ sc1Chi / 2) * (∑ ω : Ω with A ω = false, dist.prob ω) * (max 0 (sc1Z - lam)) ^ 2 =
          (∑ ω : Ω with A ω = false, dist.prob ω) * ((min b₀ sc1Chi / 2) * (max 0 (sc1Z - lam)) ^ 2) := by
        ring
      linarith [hs, hmin_eq]
    set v : ℝ := ∑ ω : Ω with A ω = false, dist.prob ω
    have hv_ge : 2 * sc1W / 3 ≤ v := by
      have htotal : (∑ ω : Ω with A ω = true, dist.prob ω) + v = 1 := by
        have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Ω)
          (fun ω => A ω = true) dist.prob).symm
        have hconv : (∑ ω : Ω with ¬(A ω = true), dist.prob ω) = v := by
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext ω; cases A ω <;> simp
        rw [hconv] at hsp
        linarith [hsp, dist.sum_one]
      have haf_le : ∑ ω, dist.prob ω * af ω ≤ (1 - v) * sc1T + v := by
        have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Ω)
          (fun ω => A ω = true) (fun ω => dist.prob ω * af ω)).symm
        have hA_part : ∑ ω : Ω with A ω = true, dist.prob ω * af ω = (1 - v) * sc1T := by
          have h1 : ∑ ω : Ω with A ω = true, dist.prob ω * af ω =
              ∑ ω : Ω with A ω = true, dist.prob ω * sc1T := by
            refine Finset.sum_congr rfl (fun ω hω => ?_)
            have hAt : A ω = true := (Finset.mem_filter.mp hω).2
            rcases hmode ω with ⟨hAf, _⟩ | ⟨_, _, haf, _⟩
            · simp [hAt] at hAf
            · rw [haf]
          rw [h1, ← Finset.sum_mul]
          have hmassA : ∑ ω : Ω with A ω = true, dist.prob ω = 1 - v := by linarith
          rw [hmassA]
        have hAc_part : ∑ ω : Ω with ¬(A ω = true), dist.prob ω * af ω ≤ v := by
          have hfilt : (Finset.univ : Finset Ω).filter (fun ω => ¬(A ω = true)) =
              (Finset.univ : Finset Ω).filter (fun ω => A ω = false) := by
            ext ω; cases A ω <;> simp
          rw [hfilt]
          calc ∑ ω : Ω with A ω = false, dist.prob ω * af ω
              ≤ ∑ ω : Ω with A ω = false, dist.prob ω * 1 := by
                refine Finset.sum_le_sum (fun ω hω => mul_le_mul_of_nonneg_left ?_ (dist.nonneg ω))
                have hAf : A ω = false := (Finset.mem_filter.mp hω).2
                rcases hmode ω with ⟨_, haf, _⟩ | ⟨hAt, _⟩
                · rw [haf]; exact (hm ω).2
                · simp [hAf] at hAt
            _ = v := by simp_rw [mul_one]; rfl
        linarith
      have hrel : sc1X ≤ (1 - v) * sc1T + v := le_trans haf_tgt haf_le
      have hX_def : sc1X = sc1T + sc1W * (sc1Z - sc1T) := rfl
      have hzt_eq : sc1Z - sc1T = 2 / 5 := by dsimp only [sc1Z, sc1T]; norm_num
      have h1mT : 1 - sc1T = 3 / 5 := by dsimp only [sc1T]; norm_num
      have hv_eq : (1 - v) * sc1T + v = sc1T + v * (1 - sc1T) := by ring
      rw [hzt_eq] at hX_def
      rw [hv_eq, h1mT] at hrel
      linarith [hrel, hX_def]
    have hmin_nn : 0 ≤ min b₀ sc1Chi := le_min hb₀_pos.le hchi_pos.le
    have hmul_v : (sc1W / 3) * min b₀ sc1Chi * (max 0 (sc1Z - lam)) ^ 2 ≤
        (min b₀ sc1Chi / 2) * v * (max 0 (sc1Z - lam)) ^ 2 := by
      have h1 : sc1W / 3 ≤ v / 2 := by linarith
      have h2 : (sc1W / 3) * min b₀ sc1Chi ≤ (min b₀ sc1Chi / 2) * v := by nlinarith
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    linarith
  · intro Δ_P lam hΔP _hlam0 _hlam1 h_lam w'' hsmall
    have hgap_pos : (0 : ℝ) < sc1Z ^ 2 - sc1Beta ^ 2 := by unfold sc1Z sc1Beta; norm_num
    have hh_nn : 0 ≤ h_lam := sq_nonneg _
    have hw_ge : sc1W ≤ w'' := by
      have hq : 0 ≤ (Δ_P + h_lam) / (sc1Z ^ 2 - sc1Beta ^ 2) :=
        div_nonneg (add_nonneg hΔP hh_nn) hgap_pos.le
      dsimp [w'']
      linarith
    have hw_lt1 : w'' < 1 := by
      dsimp [w'', h_lam] at hsmall ⊢
      have hgap_eq : sc1Z ^ 2 - sc1Beta ^ 2 = 7 / 25 := by dsimp only [sc1Z, sc1Beta]; norm_num
      rw [hgap_eq]
      dsimp only [sc1W]
      linarith [hsmall]
    have hrel : sc1X ≤ (1 - w'') * sc1T + w'' * sc1Z := by
      have h0 : (1 - sc1W) * sc1T + sc1W * sc1Z = sc1X := by unfold sc1X; ring
      have hzt : 0 < sc1Z - sc1T := by dsimp only [sc1Z, sc1T]; norm_num
      nlinarith [hw_ge, h0]
    have hgain : (1 - w'') * sc1Beta ^ 2 + w'' * sc1Z ^ 2 - (Δ_P + h_lam) = sc1U := by
      dsimp [w'']
      field_simp [hgap_pos.ne']
      unfold sc1U
      ring
    have hloss : ∀ b ∈ ({sc1Beta, sc1Z} : Set ℝ),
        (1 - Δ_P) * clippedQuadLoss lam b + Δ_P * clippedQuadLoss lam 0 ≤
          1 - b ^ 2 + Δ_P + h_lam := by
      intro b hb
      unfold clippedQuadLoss
      have hb0 : 0 ≤ b := by
        rcases hb with rfl | rfl
        · dsimp only [sc1Beta]; norm_num
        · dsimp only [sc1Z]; norm_num
      have hb_leZ : b ≤ sc1Z := by
        rcases hb with rfl | rfl
        · dsimp only [sc1Beta, sc1Z]; norm_num
        · exact le_rfl
      have hb_sq_le1 : b ^ 2 ≤ 1 := by
        rcases hb with rfl | rfl <;> [dsimp only [sc1Beta]; dsimp only [sc1Z]] <;> norm_num
      have hmax0 : max (0 : ℝ) (0 - lam) = 0 := max_eq_left (by linarith)
      rw [abs_zero, hmax0, abs_of_nonneg hb0]
      have h1_loss : 1 - b ^ 2 + (max 0 (b - lam)) ^ 2 ≤ 1 - b ^ 2 + h_lam := by
        have hle : max 0 (b - lam) ≤ max 0 (sc1Z - lam) := max_le_max le_rfl (sub_le_sub_right hb_leZ lam)
        have hsq : (max 0 (b - lam)) ^ 2 ≤ h_lam := by
          dsimp [h_lam]
          nlinarith [le_max_left (0 : ℝ) (b - lam), le_max_left (0 : ℝ) (sc1Z - lam)]
        linarith
      have h0_loss : (1 - (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = 1 := by ring
      rw [h0_loss]
      have h1m_nn : 0 ≤ 1 - Δ_P := by dsimp [h_lam] at hsmall; linarith [hsmall, hh_nn]
      have h_mon : (1 - Δ_P) * (1 - b ^ 2 + (max 0 (b - lam)) ^ 2) + Δ_P * 1 ≤
          (1 - Δ_P) * (1 - b ^ 2 + h_lam) + Δ_P * 1 := by
        have hm := mul_le_mul_of_nonneg_left h1_loss h1m_nn
        linarith
      have hid_loss : (1 - Δ_P) * (1 - b ^ 2 + h_lam) + Δ_P * 1 =
          1 - b ^ 2 + h_lam + Δ_P * (b ^ 2 - h_lam) := by ring
      have h_rem : Δ_P * (b ^ 2 - h_lam) ≤ Δ_P := by nlinarith [hΔP, hb_sq_le1, hh_nn]
      linarith [h_mon, hid_loss, h_rem]
    have hrate : w'' * phiCap sc1Z - sc1Rc ≤ 2 * (Δ_P + h_lam) := by
      have hdiff : w'' * phiCap sc1Z - sc1Rc = (phiCap sc1Z / (sc1Z ^ 2 - sc1Beta ^ 2)) * (Δ_P + h_lam) := by
        dsimp [w'']
        unfold sc1Rc
        ring
      have hphiZ_le : phiCap sc1Z < 0.37 := by
        have hl3 := log_three_tight_bounds
        have hl5 := log_five_tight_bounds
        rw [phiCap_four_fifths_eq]
        linarith [hl3.2, hl5.1]
      have hcoeff : phiCap sc1Z / (sc1Z ^ 2 - sc1Beta ^ 2) ≤ 2 := by
        rw [div_le_iff₀ hgap_pos]
        dsimp only [sc1Z, sc1Beta] at hphiZ_le ⊢
        linarith [hphiZ_le]
      rw [hdiff]
      exact mul_le_mul_of_nonneg_right hcoeff (add_nonneg hΔP hh_nn)
    exact ⟨⟨hw_ge, hw_lt1⟩, hrel, hgain, hloss, hrate⟩

end SharedCap

/-! ## Section 3: SC5–SC6a (Known-Frame Piecewise Rate & Vanishing-TC Joint Minimum) -/

section KnownFrameAndVanishingTC

/-- **SC5**: Exact piecewise minimal rate in the known-frame limit, mass rigidity identity,
quadratic onset at `4/5` with certified coefficient `0.00019363256374 < w * χ < 0.00019363256375`,
and exact small-radius read-bonus identity. -/
theorem sc5_known_frame_piecewise_minimal_rate :
    (∀ {Ω : Type*} [Fintype Ω] (dist : FinDist Ω) (A : Ω → Bool) (m : Ω → ℝ),
      let v : ℝ := ∑ ω : Ω with A ω = false, dist.prob ω
      let a' : ℝ := (∑ ω, dist.prob ω * (if A ω = false then m ω else sc1T)) - sc1X
      let g' : ℝ := (∑ ω, dist.prob ω * (if A ω = false then (m ω) ^ 2 else readGainSq sc1Beta (m ω))) - sc1U
      let E₀ : ℝ := ∑ ω, dist.prob ω * (if A ω = false then (m ω - sc1Z) ^ 2 else readGainSq sc1Beta (m ω) - sc1Beta ^ 2)
      ((sc1Z - sc1T) ^ 2 + sc1Beta ^ 2 - sc1T ^ 2) * (v - sc1W) = 2 * sc1Z * a' + E₀ - g') ∧
    (∀ lam : ℝ, sc1Beta ≤ lam → lam ≤ sc1Z →
      let A_z := (sc1Z ^ 2 - sc1Beta ^ 2) / (sc1Z - sc1T)
      let m := sc1Z + (sc1Z - lam) ^ 2 / (2 * lam - A_z)
      let v := (sc1X - sc1T) / (m - sc1T)
      A_z = 7 / 10 ∧
      sc1Z ≤ m ∧ m ≤ 22 / 25 ∧
      5 * sc1W / 6 ≤ v ∧ v ≤ sc1W ∧
      (1 - v) * sc1T + v * m = sc1X ∧
      v * clippedQuadGain lam m + (1 - v) * sc1Beta ^ 2 = sc1U) ∧
    ((0.00019363256374 : ℝ) < sc1W * sc1Chi ∧ sc1W * sc1Chi < 0.00019363256375) ∧
    (∀ lam m : ℝ, 0 ≤ lam → lam ≤ sc1Beta → 0 ≤ m → m ≤ sc1T →
      ((1 + sc1Beta * m) / 2) * clippedQuadGain lam ((m + sc1Beta) / (1 + sc1Beta * m)) +
        ((1 - sc1Beta * m) / 2) * clippedQuadGain lam (|m - sc1Beta| / (1 - sc1Beta * m)) -
        clippedQuadGain lam sc1Beta =
        (max 0 ((1 - sc1Beta * lam) * m - (sc1Beta - lam))) ^ 2 / (2 * (1 - sc1Beta * m))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Ω _ dist A m
    dsimp only
    set v : ℝ := ∑ ω : Ω with A ω = false, dist.prob ω
    have hpt : ∀ ω : Ω,
        2 * sc1Z * (dist.prob ω * (if A ω = false then m ω else sc1T)) +
          dist.prob ω * (if A ω = false then (m ω - sc1Z) ^ 2 else readGainSq sc1Beta (m ω) - sc1Beta ^ 2) -
          dist.prob ω * (if A ω = false then (m ω) ^ 2 else readGainSq sc1Beta (m ω)) =
        (if A ω = false then dist.prob ω * sc1Z ^ 2 else dist.prob ω * (2 * sc1Z * sc1T - sc1Beta ^ 2)) := by
      intro ω
      cases hA : A ω <;> simp <;> ring
    have hsum_eq :
        ∑ ω : Ω, (2 * sc1Z * (dist.prob ω * (if A ω = false then m ω else sc1T)) +
          dist.prob ω * (if A ω = false then (m ω - sc1Z) ^ 2 else readGainSq sc1Beta (m ω) - sc1Beta ^ 2) -
          dist.prob ω * (if A ω = false then (m ω) ^ 2 else readGainSq sc1Beta (m ω))) =
        v * sc1Z ^ 2 + (1 - v) * (2 * sc1Z * sc1T - sc1Beta ^ 2) := by
      simp_rw [hpt]
      have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Ω)
        (fun ω => A ω = false) (fun ω => dist.prob ω)).symm
      have h1v : ∑ ω : Ω with ¬(A ω = false), dist.prob ω = 1 - v := by
        linarith [hsp, dist.sum_one]
      have hs := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Ω)
        (fun ω => A ω = false)
        (fun ω => if A ω = false then dist.prob ω * sc1Z ^ 2 else dist.prob ω * (2 * sc1Z * sc1T - sc1Beta ^ 2))).symm
      have hf : ∑ ω : Ω with A ω = false,
          (if A ω = false then dist.prob ω * sc1Z ^ 2 else dist.prob ω * (2 * sc1Z * sc1T - sc1Beta ^ 2)) =
          v * sc1Z ^ 2 := by
        have hcongr : ∑ ω : Ω with A ω = false,
            (if A ω = false then dist.prob ω * sc1Z ^ 2 else dist.prob ω * (2 * sc1Z * sc1T - sc1Beta ^ 2)) =
            ∑ ω : Ω with A ω = false, dist.prob ω * sc1Z ^ 2 := by
          refine Finset.sum_congr rfl (fun ω hω => ?_)
          have hmem : A ω = false := (Finset.mem_filter.mp hω).2
          simp [hmem]
        rw [hcongr, ← Finset.sum_mul]
      have hn : ∑ ω : Ω with ¬(A ω = false),
          (if A ω = false then dist.prob ω * sc1Z ^ 2 else dist.prob ω * (2 * sc1Z * sc1T - sc1Beta ^ 2)) =
          (1 - v) * (2 * sc1Z * sc1T - sc1Beta ^ 2) := by
        have hcongr : ∑ ω : Ω with ¬(A ω = false),
            (if A ω = false then dist.prob ω * sc1Z ^ 2 else dist.prob ω * (2 * sc1Z * sc1T - sc1Beta ^ 2)) =
            ∑ ω : Ω with ¬(A ω = false), dist.prob ω * (2 * sc1Z * sc1T - sc1Beta ^ 2) := by
          refine Finset.sum_congr rfl (fun ω hω => ?_)
          have hmem : ¬(A ω = false) := (Finset.mem_filter.mp hω).2
          simp [hmem]
        rw [hcongr, ← Finset.sum_mul, h1v]
      linarith [hs, hf, hn]
    have hsplit_lhs :
        2 * sc1Z * ((∑ ω, dist.prob ω * (if A ω = false then m ω else sc1T)) - sc1X) +
          (∑ ω, dist.prob ω * (if A ω = false then (m ω - sc1Z) ^ 2 else readGainSq sc1Beta (m ω) - sc1Beta ^ 2)) -
          ((∑ ω, dist.prob ω * (if A ω = false then (m ω) ^ 2 else readGainSq sc1Beta (m ω))) - sc1U) =
        (∑ ω : Ω, (2 * sc1Z * (dist.prob ω * (if A ω = false then m ω else sc1T)) +
          dist.prob ω * (if A ω = false then (m ω - sc1Z) ^ 2 else readGainSq sc1Beta (m ω) - sc1Beta ^ 2) -
          dist.prob ω * (if A ω = false then (m ω) ^ 2 else readGainSq sc1Beta (m ω)))) -
          2 * sc1Z * sc1X + sc1U := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [hsplit_lhs, hsum_eq]
    unfold sc1X sc1U
    ring
  · intro lam hlam_lo hlam_hi
    dsimp only
    set A_z := (sc1Z ^ 2 - sc1Beta ^ 2) / (sc1Z - sc1T)
    have hAz_eq : A_z = 7 / 10 := by dsimp [A_z]; unfold sc1Z sc1Beta sc1T; norm_num
    set m := sc1Z + (sc1Z - lam) ^ 2 / (2 * lam - A_z)
    set v := (sc1X - sc1T) / (m - sc1T)
    have hden_ge : 1 / 2 ≤ 2 * lam - A_z := by
      rw [hAz_eq]; dsimp only [sc1Beta] at hlam_lo; linarith
    have hm_ge : sc1Z ≤ m := by
      dsimp [m]
      have : 0 ≤ (sc1Z - lam) ^ 2 / (2 * lam - A_z) := by positivity
      linarith
    have hm_le : m ≤ 22 / 25 := by
      dsimp [m]
      have hnum_le : (sc1Z - lam) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
        dsimp only [sc1Z, sc1Beta] at hlam_lo hlam_hi ⊢
        nlinarith
      have hdiv_le : (sc1Z - lam) ^ 2 / (2 * lam - A_z) ≤ (1 / 5 : ℝ) ^ 2 / (1 / 2) := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith
      dsimp only [sc1Z] at hdiv_le ⊢
      linarith
    have hm_t_pos : 0 < m - sc1T := by dsimp only [sc1Z, sc1T] at hm_ge ⊢; linarith
    have hm_t_le : m - sc1T ≤ 12 / 25 := by dsimp only [sc1T] at hm_le ⊢; linarith
    have hX_T : sc1X - sc1T = sc1W * (sc1Z - sc1T) := by unfold sc1X; ring
    have hv_ge : 5 * sc1W / 6 ≤ v := by
      dsimp [v]
      rw [hX_T, le_div_iff₀ hm_t_pos]
      dsimp only [sc1Z, sc1T, sc1W] at hm_t_le ⊢
      nlinarith
    have hv_le : v ≤ sc1W := by
      dsimp [v]
      rw [hX_T, div_le_iff₀ hm_t_pos]
      dsimp only [sc1Z, sc1T, sc1W] at hm_ge ⊢
      nlinarith
    have hrel : (1 - v) * sc1T + v * m = sc1X := by
      dsimp [v]
      field_simp [hm_t_pos.ne']
      ring
    have hgain : v * clippedQuadGain lam m + (1 - v) * sc1Beta ^ 2 = sc1U := by
      have hm_nn : 0 ≤ m := by dsimp only [sc1Z] at hm_ge; linarith
      have hm_ge_lam : lam ≤ m := by linarith
      unfold clippedQuadGain
      rw [abs_of_nonneg hm_nn, max_eq_right (sub_nonneg.mpr hm_ge_lam)]
      have hm_quad : m ^ 2 - (m - lam) ^ 2 - sc1Beta ^ 2 = A_z * (m - sc1T) := by
        set q : ℝ := 2 * lam - 7 / 10
        have hq_ne : q ≠ 0 := by dsimp [q]; linarith
        have hm_eq : m = 4 / 5 + (4 / 5 - lam) ^ 2 / q := by
          dsimp [m, q]
          rw [hAz_eq]
          unfold sc1Z
          rfl
        rw [hm_eq, hAz_eq]
        dsimp only [sc1Z, sc1Beta, sc1T]
        field_simp [hq_ne]
        ring
      have hid1 : v * (m ^ 2 - (m - lam) ^ 2) + (1 - v) * sc1Beta ^ 2 =
          v * (m ^ 2 - (m - lam) ^ 2 - sc1Beta ^ 2) + sc1Beta ^ 2 := by ring
      rw [hid1, hm_quad]
      dsimp [v, A_z]
      have hzt : sc1Z - sc1T ≠ 0 := by dsimp only [sc1Z, sc1T]; norm_num
      field_simp [hm_t_pos.ne', hzt]
      rw [hX_T]
      unfold sc1U
      ring
    exact ⟨hAz_eq, hm_ge, hm_le, hv_ge, hv_le, hrel, hgain⟩
  · have hlog3 := log_three_tight_bounds
    have hlog5 := log_five_tight_bounds
    have hChi_eq : sc1Chi = (25 / 9 : ℝ) * Real.log 5 - (35 / 9 : ℝ) * Real.log 3 := by
      unfold sc1Chi
      rw [phiCapDeriv_four_fifths_eq, phiCap_four_fifths_eq]
      dsimp only [sc1Z, sc1T, sc1Beta]
      ring
    rw [hChi_eq]
    dsimp only [sc1W]
    constructor <;> linarith [hlog3.1, hlog3.2, hlog5.1, hlog5.2]
  · intro lam m hlam0 hlam_le hm0 hm_le
    have hβ_pos : 0 < sc1Beta := by dsimp only [sc1Beta]; norm_num
    have hden1 : 0 < 1 + sc1Beta * m := by nlinarith
    have hden2 : 0 < 1 - sc1Beta * m := by dsimp only [sc1Beta, sc1T] at hm_le ⊢; nlinarith
    have hp1_nn : 0 ≤ (m + sc1Beta) / (1 + sc1Beta * m) := by positivity
    have hp1_ge_lam : lam ≤ (m + sc1Beta) / (1 + sc1Beta * m) := by
      have hlam_beta : lam * sc1Beta ≤ 1 := by dsimp only [sc1Beta] at hlam_le ⊢; nlinarith
      rw [le_div_iff₀ hden1]
      dsimp only [sc1Beta] at hlam_le ⊢
      nlinarith [hlam_beta]
    have hp2_val : |m - sc1Beta| = sc1Beta - m := by
      rw [abs_sub_comm, abs_of_nonneg (by dsimp only [sc1T, sc1Beta] at hm_le ⊢; linarith)]
    unfold clippedQuadGain
    rw [abs_of_nonneg hβ_pos.le, max_eq_right (sub_nonneg.mpr hlam_le),
      abs_of_nonneg hp1_nn, max_eq_right (sub_nonneg.mpr hp1_ge_lam),
      abs_of_nonneg (div_nonneg (abs_nonneg _) hden2.le), hp2_val]
    rcases le_or_gt ((sc1Beta - m) / (1 - sc1Beta * m)) lam with hbelow | habove
    · have hmax_branch : (1 - sc1Beta * lam) * m - (sc1Beta - lam) ≥ 0 := by
        have h1 := (div_le_iff₀ hden2).mp hbelow
        linarith
      rw [max_eq_left (sub_nonpos.mpr hbelow), max_eq_right hmax_branch]
      field_simp [hden1.ne', hden2.ne']
      ring
    · have hmax_branch : (1 - sc1Beta * lam) * m - (sc1Beta - lam) ≤ 0 := by
        have h1 := (lt_div_iff₀ hden2).mp habove
        linarith
      rw [max_eq_right (sub_pos.mpr habove).le, max_eq_left hmax_branch]
      field_simp [hden1.ne', hden2.ne']
      ring

noncomputable def sc6T (β : ℝ) : ℝ := 3 * β / 5
noncomputable def sc6Z (β : ℝ) : ℝ := 4 * β / 3
noncomputable def sc6X (β : ℝ) : ℝ := sc6T β + sc1W * (sc6Z β - sc6T β)
noncomputable def sc6U (β : ℝ) : ℝ := β ^ 2 + sc1W * ((sc6Z β) ^ 2 - β ^ 2)

noncomputable def sc6Rc (β : ℝ) : ℝ := sc1W * phiCap (sc6Z β)

noncomputable def sc6Chi (β : ℝ) : ℝ :=
  ((sc6Z β - sc6T β) * phiCapDeriv (sc6Z β) - phiCap (sc6Z β)) /
    ((sc6Z β - sc6T β) ^ 2 + β ^ 2 - (sc6T β) ^ 2)

noncomputable def sc6Alpha (β : ℝ) : ℝ :=
  phiCapDeriv (sc6Z β) - 2 * sc6Z β * sc6Chi β

noncomputable def sc6BDelta (K H d n : ℕ) (β : ℝ) (Δ : ℕ → ℝ) : ℝ :=
  if d ≤ K ∧ d ≤ H then
    ((Finset.range (K - d + 1)).image
      (fun j => logDepthPenalty n j + phiCap β * Δ (K - d - j))).min'
      (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩)
  else 0

private lemma finset_weighted_cs {Ω : Type*} (S : Finset Ω) (p m : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) :
    (∑ ω ∈ S, p ω * m ω) ^ 2 ≤ (∑ ω ∈ S, p ω) * ∑ ω ∈ S, p ω * (m ω) ^ 2 := by
  have hdiff_nn : 0 ≤ ∑ ω ∈ S, ∑ ω' ∈ S, p ω * p ω' * (m ω - m ω') ^ 2 :=
    Finset.sum_nonneg (fun ω _ => Finset.sum_nonneg (fun ω' _ =>
      mul_nonneg (mul_nonneg (hp ω) (hp ω')) (sq_nonneg _)))
  have hid : ∀ ω ω' : Ω,
      p ω * p ω' * (m ω - m ω') ^ 2 =
        p ω' * (p ω * (m ω) ^ 2) + p ω * (p ω' * (m ω') ^ 2) -
          2 * (p ω * m ω) * (p ω' * m ω') := fun ω ω' => by ring
  have hsum_eq :
      ∑ ω ∈ S, ∑ ω' ∈ S, p ω * p ω' * (m ω - m ω') ^ 2 =
        2 * (∑ ω ∈ S, p ω) * (∑ ω ∈ S, p ω * (m ω) ^ 2) - 2 * (∑ ω ∈ S, p ω * m ω) ^ 2 := by
    simp_rw [hid, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ x ∈ S, ∑ y ∈ S, p y * (p x * (m x) ^ 2)) =
        (∑ y ∈ S, p y) * ∑ x ∈ S, p x * (m x) ^ 2 := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    have h2 : (∑ x ∈ S, ∑ y ∈ S, p x * (p y * (m y) ^ 2)) =
        (∑ x ∈ S, p x) * ∑ y ∈ S, p y * (m y) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h3 : (∑ x ∈ S, ∑ y ∈ S, 2 * (p x * m x) * (p y * m y)) =
        2 * (∑ x ∈ S, p x * m x) ^ 2 := by
      have h3a : ∀ x : Ω, (∑ y ∈ S, 2 * (p x * m x) * (p y * m y)) =
          (2 * (p x * m x)) * ∑ y ∈ S, p y * m y := fun x => by
        rw [Finset.mul_sum]
      simp_rw [h3a, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [h1, h2, h3]
    ring
  linarith [hdiff_nn, hsum_eq]

private lemma sc6_part1_multiplier :
    ∀ β : ℝ, 0 < β → β ≤ 1 / 10 →
      (1 / 20 : ℝ) < sc6Chi β ∧ sc6Chi β < 1 / 10 ∧ β < sc6Alpha β ∧
      (∀ m ∈ Set.Icc (0 : ℝ) 1,
        sc6Rc β + sc6Alpha β * (m - sc6X β) + sc6Chi β * (m ^ 2 - sc6U β) +
          ((1 - 2 * sc6Chi β) / 2) * (m - sc6Z β) ^ 2 ≤ phiCap m) ∧
      (∀ m ∈ Set.Icc (0 : ℝ) (sc6T β),
        sc6Rc β + sc6Alpha β * (sc6T β - sc6X β) + sc6Chi β * (readGainSq β m - sc6U β) ≤
          phiCap m) := by
  intro β hβ0 hβ_le
  have hz0 : 0 ≤ sc6Z β := by unfold sc6Z; linarith
  have hz1 : sc6Z β ≤ 2 / 15 := by unfold sc6Z; linarith
  have hz_lt1 : sc6Z β < 1 := by linarith
  have hbd := phiCap_and_deriv_bounds hz0 hz_lt1
  have hden_eq : (sc6Z β - sc6T β) ^ 2 + β ^ 2 - (sc6T β) ^ 2 = (53 / 45 : ℝ) * β ^ 2 := by
    unfold sc6Z sc6T; ring
  have hden_pos : 0 < (53 / 45 : ℝ) * β ^ 2 := by positivity
  have h1mz2 : 1 - (sc6Z β) ^ 2 ≥ 1 - (2 / 15 : ℝ) ^ 2 := by
    have : (sc6Z β) ^ 2 ≤ (2 / 15 : ℝ) ^ 2 := by nlinarith
    linarith
  have hphi_hi : phiCap (sc6Z β) ≤ (200 / 221 : ℝ) * β ^ 2 := by
    have h1 : (sc6Z β) ^ 2 / (2 * (1 - (sc6Z β) ^ 2)) ≤ (sc6Z β) ^ 2 / (2 * (1 - (2 / 15 : ℝ) ^ 2)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
    have h2 : (sc6Z β) ^ 2 / (2 * (1 - (2 / 15 : ℝ) ^ 2)) = (200 / 221 : ℝ) * β ^ 2 := by
      unfold sc6Z; ring
    linarith [hbd.2.2.2]
  have hphi_lo : (8 / 9 : ℝ) * β ^ 2 ≤ phiCap (sc6Z β) := by
    have : (sc6Z β) ^ 2 / 2 = (8 / 9 : ℝ) * β ^ 2 := by unfold sc6Z; ring
    linarith [hbd.2.2.1]
  have hd_lo : (44 / 45 : ℝ) * β ^ 2 ≤ (sc6Z β - sc6T β) * phiCapDeriv (sc6Z β) := by
    have hzt : 0 ≤ sc6Z β - sc6T β := by unfold sc6Z sc6T; linarith
    have hmul := mul_le_mul_of_nonneg_left hbd.1 hzt
    have heq : (sc6Z β - sc6T β) * sc6Z β = (44 / 45 : ℝ) * β ^ 2 := by
      unfold sc6Z sc6T; ring
    linarith
  have hd_hi : (sc6Z β - sc6T β) * phiCapDeriv (sc6Z β) ≤ (220 / 221 : ℝ) * β ^ 2 := by
    have hzt : 0 ≤ sc6Z β - sc6T β := by unfold sc6Z sc6T; linarith
    have hdiv : sc6Z β / (1 - (sc6Z β) ^ 2) ≤ sc6Z β / (1 - (2 / 15 : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left hz0 (by norm_num) h1mz2
    have heq : (sc6Z β - sc6T β) * (sc6Z β / (1 - (2 / 15 : ℝ) ^ 2)) = (220 / 221 : ℝ) * β ^ 2 := by
      unfold sc6Z sc6T; ring
    have hmul := mul_le_mul_of_nonneg_left (le_trans hbd.2.1 hdiv) hzt
    linarith
  have hchi_lo : (1 / 20 : ℝ) < sc6Chi β := by
    unfold sc6Chi
    rw [hden_eq, lt_div_iff₀ hden_pos]
    nlinarith [sq_pos_of_pos hβ0]
  have hchi_hi : sc6Chi β < 1 / 10 := by
    unfold sc6Chi
    rw [hden_eq, div_lt_iff₀ hden_pos]
    nlinarith [sq_pos_of_pos hβ0]
  have halpha_gt : β < sc6Alpha β := by
    unfold sc6Alpha
    have h1 : sc6Z β ≤ phiCapDeriv (sc6Z β) := hbd.1
    have h2 : sc6Z β * sc6Chi β ≤ sc6Z β * (1 / 10) :=
      mul_le_mul_of_nonneg_left hchi_hi.le hz0
    unfold sc6Z at h1 h2 ⊢
    linarith
  have hstop : ∀ m ∈ Set.Icc (0 : ℝ) 1,
      sc6Rc β + sc6Alpha β * (m - sc6X β) + sc6Chi β * (m ^ 2 - sc6U β) +
        ((1 - 2 * sc6Chi β) / 2) * (m - sc6Z β) ^ 2 ≤ phiCap m := by
    intro m hm
    have hq := phiCap_quadratic_lower (z := sc6Z β) (m := m) (by linarith) hz_lt1
      (by linarith [hm.1]) hm.2
    have hid : phiCap (sc6Z β) + phiCapDeriv (sc6Z β) * (m - sc6Z β) +
        (1 / 2 : ℝ) * (m - sc6Z β) ^ 2 =
        sc6Rc β + sc6Alpha β * (m - sc6X β) + sc6Chi β * (m ^ 2 - sc6U β) +
          ((1 - 2 * sc6Chi β) / 2) * (m - sc6Z β) ^ 2 := by
      unfold sc6Rc sc6Alpha sc6Chi sc6X sc6U
      rw [hden_eq]
      dsimp only [sc6Z, sc6T, sc1W]
      field_simp [hβ0.ne']
      ring
    linarith
  have hread : ∀ m ∈ Set.Icc (0 : ℝ) (sc6T β),
      sc6Rc β + sc6Alpha β * (sc6T β - sc6X β) + sc6Chi β * (readGainSq β m - sc6U β) ≤
        phiCap m := by
    intro m hm
    have hm1 : m ≤ 1 := by dsimp only [sc6T] at hm; linarith [hm.2]
    have hphi_m : m ^ 2 / 2 ≤ phiCap m := phiCap_ge_sq_div_two (by linarith [hm.1]) hm1
    have h0 : sc6Rc β + sc6Alpha β * (sc6T β - sc6X β) + sc6Chi β * (β ^ 2 - sc6U β) = 0 := by
      unfold sc6Rc sc6Alpha sc6Chi sc6X sc6U
      rw [hden_eq]
      dsimp only [sc6Z, sc6T, sc1W]
      field_simp [hβ0.ne']
      ring
    have hden_ge : 1 - β ^ 2 ≤ 1 - β ^ 2 * m ^ 2 := by
      have hm2_le : m ^ 2 ≤ 1 := by nlinarith [hm.1, hm1]
      nlinarith [sq_nonneg β]
    have h1mb2 : 0 < 1 - β ^ 2 := by nlinarith
    have hgain_le : readGainSq β m - β ^ 2 ≤ (1 - β ^ 2) * m ^ 2 := by
      unfold readGainSq
      have hdiv : (1 - β ^ 2) ^ 2 * m ^ 2 / (1 - β ^ 2 * m ^ 2) ≤
          (1 - β ^ 2) ^ 2 * m ^ 2 / (1 - β ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) h1mb2 hden_ge
      have hsimp : (1 - β ^ 2) ^ 2 * m ^ 2 / (1 - β ^ 2) = (1 - β ^ 2) * m ^ 2 := by
        field_simp [h1mb2.ne']
      linarith
    have hcoeff_le : sc6Chi β * (1 - β ^ 2) ≤ 1 / 2 := by
      have h1 : 1 - β ^ 2 ≤ 1 := by nlinarith [sq_nonneg β]
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith [hchi_lo] : 0 ≤ sc6Chi β)
      linarith [hchi_hi]
    have hmul : sc6Chi β * (readGainSq β m - β ^ 2) ≤ sc6Chi β * ((1 - β ^ 2) * m ^ 2) :=
      mul_le_mul_of_nonneg_left hgain_le (by linarith [hchi_lo] : 0 ≤ sc6Chi β)
    have h2 : sc6Chi β * ((1 - β ^ 2) * m ^ 2) = (sc6Chi β * (1 - β ^ 2)) * m ^ 2 := by ring
    have h3 : (sc6Chi β * (1 - β ^ 2)) * m ^ 2 ≤ (1 / 2 : ℝ) * m ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg m)
    have h4 : sc6Rc β + sc6Alpha β * (sc6T β - sc6X β) + sc6Chi β * (readGainSq β m - sc6U β) =
        (sc6Rc β + sc6Alpha β * (sc6T β - sc6X β) + sc6Chi β * (β ^ 2 - sc6U β)) +
          sc6Chi β * (readGainSq β m - β ^ 2) := by ring
    linarith [h0, hmul, h2, h3, h4, hphi_m]
  exact ⟨hchi_lo, hchi_hi, halpha_gt, hstop, hread⟩

private lemma sc6_part2_stop_mass :
    ∀ {Ω : Type*} [Fintype Ω] (dist : FinDist Ω)
      (A : Ω → Bool) (m af : Ω → ℝ) (β s J : ℝ),
      0 < β → β ≤ 1 / 10 → 0 ≤ s → s < β ^ 2 / 1200 →
      (∀ ω, m ω ∈ Set.Icc (0 : ℝ) 1) →
      (∀ ω, (A ω = false ∧ af ω = m ω) ∨ (A ω = true ∧ af ω = sc6T β)) →
      sc6X β ≤ ∑ ω, dist.prob ω * af ω →
      J = ∑ ω, dist.prob ω * phiCap (m ω) →
      J ≤ sc6Rc β + s →
      (1 / 2 : ℝ) * sc1W ^ 2 * (11 / 15) ^ 2 ≤ ∑ ω : Ω with A ω = false, dist.prob ω := by
  intro Ω _ dist A m af β s J hβ0 hβ_le _hs0 _hs_lt hm hmode haf_tgt hJ_def hJ_le
  set v : ℝ := ∑ ω : Ω with A ω = false, dist.prob ω
  have htotal : (∑ ω : Ω with A ω = true, dist.prob ω) + v = 1 := by
    have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Ω)
      (fun ω => A ω = true) dist.prob).symm
    have hconv : (∑ ω : Ω with ¬(A ω = true), dist.prob ω) = v := by
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext ω; cases A ω <;> simp
    rw [hconv] at hsp
    linarith [hsp, dist.sum_one]
  have haf_split :
      ∑ ω, dist.prob ω * af ω = (1 - v) * sc6T β + ∑ ω : Ω with A ω = false, dist.prob ω * m ω := by
    have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Ω)
      (fun ω => A ω = true) (fun ω => dist.prob ω * af ω)).symm
    have hA_part : ∑ ω : Ω with A ω = true, dist.prob ω * af ω = (1 - v) * sc6T β := by
      have h1 : ∑ ω : Ω with A ω = true, dist.prob ω * af ω =
          ∑ ω : Ω with A ω = true, dist.prob ω * sc6T β := by
        refine Finset.sum_congr rfl (fun ω hω => ?_)
        have hAt : A ω = true := (Finset.mem_filter.mp hω).2
        rcases hmode ω with ⟨hAf, _⟩ | ⟨_, haf⟩
        · simp [hAt] at hAf
        · rw [haf]
      rw [h1, ← Finset.sum_mul]
      have hmassA : ∑ ω : Ω with A ω = true, dist.prob ω = 1 - v := by linarith
      rw [hmassA]
    have hAc_part : ∑ ω : Ω with ¬(A ω = true), dist.prob ω * af ω =
        ∑ ω : Ω with A ω = false, dist.prob ω * m ω := by
      have hfilt : (Finset.univ : Finset Ω).filter (fun ω => ¬(A ω = true)) =
          (Finset.univ : Finset Ω).filter (fun ω => A ω = false) := by
        ext ω; cases A ω <;> simp
      rw [hfilt]
      refine Finset.sum_congr rfl (fun ω hω => ?_)
      have hAf : A ω = false := (Finset.mem_filter.mp hω).2
      rcases hmode ω with ⟨_, haf⟩ | ⟨hAt, _⟩
      · rw [haf]
      · simp [hAf] at hAt
    linarith [hsp, hA_part, hAc_part]
  have hdiff_m : sc1W * (sc6Z β - sc6T β) ≤ ∑ ω : Ω with A ω = false, dist.prob ω * m ω := by
    have h0 : sc6X β - (1 - v) * sc6T β = sc1W * (sc6Z β - sc6T β) + v * sc6T β := by
      unfold sc6X; ring
    have hv_nn : 0 ≤ v := Finset.sum_nonneg (fun _ _ => dist.nonneg _)
    have ht_nn : 0 ≤ sc6T β := by unfold sc6T; linarith
    nlinarith [haf_tgt, haf_split, h0]
  have hzt_eq : sc6Z β - sc6T β = (11 / 15 : ℝ) * β := by unfold sc6Z sc6T; ring
  have hcs_sq : (sc1W * (11 / 15 : ℝ) * β) ^ 2 ≤
      v * ∑ ω : Ω with A ω = false, dist.prob ω * (m ω) ^ 2 := by
    have hsum_sq : (∑ ω : Ω with A ω = false, dist.prob ω * m ω) ^ 2 ≤
        v * ∑ ω : Ω with A ω = false, dist.prob ω * (m ω) ^ 2 :=
      finset_weighted_cs ((Finset.univ : Finset Ω).filter (fun ω => A ω = false))
        dist.prob m dist.nonneg
    have h1 : 0 ≤ sc1W * (11 / 15 : ℝ) * β := by dsimp only [sc1W]; positivity
    have h2 : sc1W * (11 / 15 : ℝ) * β ≤ ∑ ω : Ω with A ω = false, dist.prob ω * m ω := by
      have hid : sc1W * (11 / 15 : ℝ) * β = sc1W * ((11 / 15 : ℝ) * β) := by ring
      rw [hzt_eq] at hdiff_m
      linarith [hdiff_m, hid]
    exact le_trans (pow_le_pow_left₀ h1 h2 2) hsum_sq
  have hEm2_le : ∑ ω : Ω with A ω = false, dist.prob ω * (m ω) ^ 2 ≤ 2 * J := by
    have hsub : ∑ ω : Ω with A ω = false, dist.prob ω * (m ω) ^ 2 ≤
        ∑ ω : Ω, dist.prob ω * (m ω) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum (fun ω _ => ?_)
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (dist.nonneg ω) (sq_nonneg _)
    have hphi_ge : ∑ ω : Ω, dist.prob ω * ((m ω) ^ 2 / 2) ≤ J := by
      rw [hJ_def]
      refine Finset.sum_le_sum (fun ω _ => ?_)
      exact mul_le_mul_of_nonneg_left (phiCap_ge_sq_div_two (by linarith [(hm ω).1]) (hm ω).2)
        (dist.nonneg ω)
    have hpt2 : ∀ ω : Ω, dist.prob ω * ((m ω) ^ 2 / 2) = (dist.prob ω * (m ω) ^ 2) * (2 : ℝ)⁻¹ :=
      fun ω => by ring
    have hdiv2 : ∑ ω : Ω, dist.prob ω * ((m ω) ^ 2 / 2) =
        (∑ ω : Ω, dist.prob ω * (m ω) ^ 2) / 2 := by
      simp_rw [hpt2, ← Finset.sum_mul, ← div_eq_mul_inv]
    linarith [hsub, hphi_ge, hdiv2]
  have hJ_le_b2 : J ≤ β ^ 2 := by
    have hz0 : 0 ≤ sc6Z β := by unfold sc6Z; linarith
    have hz_lt1 : sc6Z β < 1 := by unfold sc6Z; linarith
    have hphiZ : phiCap (sc6Z β) ≤ (200 / 221 : ℝ) * β ^ 2 := by
      have hbd := phiCap_and_deriv_bounds hz0 hz_lt1
      have h1 : (sc6Z β) ^ 2 / (2 * (1 - (sc6Z β) ^ 2)) ≤ (sc6Z β) ^ 2 / (2 * (1 - (2 / 15 : ℝ) ^ 2)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by unfold sc6Z; nlinarith)
      have h2 : (sc6Z β) ^ 2 / (2 * (1 - (2 / 15 : ℝ) ^ 2)) = (200 / 221 : ℝ) * β ^ 2 := by
        unfold sc6Z; ring
      linarith [hbd.2.2.2]
    have hRc_le : sc6Rc β ≤ sc1W * (200 / 221 : ℝ) * β ^ 2 := by
      unfold sc6Rc
      have hw : (0 : ℝ) ≤ sc1W := by unfold sc1W; norm_num
      have hm1 := mul_le_mul_of_nonneg_left hphiZ hw
      linarith [hm1, show sc1W * ((200 / 221 : ℝ) * β ^ 2) = sc1W * (200 / 221 : ℝ) * β ^ 2 by ring]
    unfold sc1W at hRc_le
    linarith [hJ_le, hRc_le, _hs_lt]
  have hcomb : (sc1W * (11 / 15 : ℝ) * β) ^ 2 ≤ v * (2 * β ^ 2) := by
    have hv_nn : 0 ≤ v := Finset.sum_nonneg (fun _ _ => dist.nonneg _)
    have hEm2_le_b2 : ∑ ω : Ω with A ω = false, dist.prob ω * (m ω) ^ 2 ≤ 2 * β ^ 2 := by
      linarith [hEm2_le, hJ_le_b2]
    exact le_trans hcs_sq (mul_le_mul_of_nonneg_left hEm2_le_b2 hv_nn)
  have hb2_pos : 0 < β ^ 2 := sq_pos_of_pos hβ0
  have heq1 : (sc1W * (11 / 15 : ℝ) * β) ^ 2 = ((sc1W ^ 2 * (11 / 15 : ℝ) ^ 2)) * β ^ 2 := by ring
  have heq2 : v * (2 * β ^ 2) = 2 * (v * β ^ 2) := by ring
  have hfinal : (1 / 2 : ℝ) * sc1W ^ 2 * (11 / 15 : ℝ) ^ 2 * β ^ 2 ≤ v * β ^ 2 := by
    linarith [hcomb, heq1, heq2]
  exact le_of_mul_le_mul_right hfinal hb2_pos

private lemma sc6_part3_panel :
    ∀ (β Δ_P lam : ℝ), 0 < β → β ≤ 1 / 10 → 0 ≤ Δ_P → Δ_P ≤ 1 / 64 →
      β ≤ lam → lam ≤ 1 →
      let w_plus := sc1W + ((sc6Z β) ^ 2 * Δ_P + (max 0 (sc6Z β - lam)) ^ 2) / ((sc6Z β) ^ 2 - β ^ 2)
      (sc1W ≤ w_plus ∧ w_plus ≤ sc1W + 5 / 28 ∧ w_plus < 1) ∧
      (13 / 9 : ℝ) * β ^ 2 > sc6U β := by
  intro β Δ_P lam hβ0 _hβ_le hΔ0 hΔ_le hlam_lo _hlam_hi
  dsimp only
  have hgap_eq : (sc6Z β) ^ 2 - β ^ 2 = (7 / 9 : ℝ) * β ^ 2 := by unfold sc6Z; ring
  have hgap_pos : 0 < (sc6Z β) ^ 2 - β ^ 2 := by rw [hgap_eq]; positivity
  have hnum_nn : 0 ≤ (sc6Z β) ^ 2 * Δ_P + (max 0 (sc6Z β - lam)) ^ 2 := by positivity
  have hnum_le : (sc6Z β) ^ 2 * Δ_P + (max 0 (sc6Z β - lam)) ^ 2 ≤ (5 / 36 : ℝ) * β ^ 2 := by
    have h1 : (sc6Z β) ^ 2 * Δ_P ≤ (16 / 9 : ℝ) * β ^ 2 * (1 / 64) := by
      have hzsq : (sc6Z β) ^ 2 = (16 / 9 : ℝ) * β ^ 2 := by unfold sc6Z; ring
      rw [hzsq]
      exact mul_le_mul_of_nonneg_left hΔ_le (by positivity)
    have h2 : (max 0 (sc6Z β - lam)) ^ 2 ≤ (1 / 9 : ℝ) * β ^ 2 := by
      have hdiff : sc6Z β - lam ≤ β / 3 := by unfold sc6Z; linarith
      rcases le_or_gt (sc6Z β) lam with hle | hlt
      · rw [max_eq_left (sub_nonpos.mpr hle), zero_pow (by norm_num)]; positivity
      · rw [max_eq_right (sub_pos.mpr hlt).le]; nlinarith
    linarith [h1, h2]
  have hfrac_le : ((sc6Z β) ^ 2 * Δ_P + (max 0 (sc6Z β - lam)) ^ 2) / ((sc6Z β) ^ 2 - β ^ 2) ≤ 5 / 28 := by
    rw [div_le_iff₀ hgap_pos, hgap_eq]
    linarith [hnum_le]
  have hw_ge : sc1W ≤ sc1W + ((sc6Z β) ^ 2 * Δ_P + (max 0 (sc6Z β - lam)) ^ 2) / ((sc6Z β) ^ 2 - β ^ 2) := by
    linarith [div_nonneg hnum_nn hgap_pos.le]
  have hw_le : sc1W + ((sc6Z β) ^ 2 * Δ_P + (max 0 (sc6Z β - lam)) ^ 2) / ((sc6Z β) ^ 2 - β ^ 2) ≤ sc1W + 5 / 28 := by
    linarith [hfrac_le]
  have hw_lt1 : sc1W + ((sc6Z β) ^ 2 * Δ_P + (max 0 (sc6Z β - lam)) ^ 2) / ((sc6Z β) ^ 2 - β ^ 2) < 1 := by
    unfold sc1W at hw_le ⊢; linarith
  have hu_lt : sc6U β < (13 / 9 : ℝ) * β ^ 2 := by
    have hu_eq : sc6U β = (1 + sc1W * (7 / 9)) * β ^ 2 := by unfold sc6U sc6Z; ring
    rw [hu_eq]
    have hc : 1 + sc1W * (7 / 9 : ℝ) < 13 / 9 := by unfold sc1W; norm_num
    exact mul_lt_mul_of_pos_right hc (sq_pos_of_pos hβ0)
  exact ⟨⟨hw_ge, hw_le, hw_lt1⟩, hu_lt⟩

/-- **SC6**: Joint vanishing-TC minimum across `0 < β ≤ 1/10`, uniform multiplier bounds
`1/20 < χ < 1/10`, `α > β`, uniform stop-mass floor independent of `β`, and both
panel and no-panel upper constructions. -/
theorem sc6_vanishing_tc_minimum :
    (∀ β : ℝ, 0 < β → β ≤ 1 / 10 →
      (1 / 20 : ℝ) < sc6Chi β ∧ sc6Chi β < 1 / 10 ∧ β < sc6Alpha β ∧
      (∀ m ∈ Set.Icc (0 : ℝ) 1,
        sc6Rc β + sc6Alpha β * (m - sc6X β) + sc6Chi β * (m ^ 2 - sc6U β) +
          ((1 - 2 * sc6Chi β) / 2) * (m - sc6Z β) ^ 2 ≤ phiCap m) ∧
      (∀ m ∈ Set.Icc (0 : ℝ) (sc6T β),
        sc6Rc β + sc6Alpha β * (sc6T β - sc6X β) + sc6Chi β * (readGainSq β m - sc6U β) ≤
          phiCap m)) ∧
    (∀ {Ω : Type*} [Fintype Ω] (dist : FinDist Ω)
      (A : Ω → Bool) (m af : Ω → ℝ) (β s J : ℝ),
      0 < β → β ≤ 1 / 10 → 0 ≤ s → s < β ^ 2 / 1200 →
      (∀ ω, m ω ∈ Set.Icc (0 : ℝ) 1) →
      (∀ ω, (A ω = false ∧ af ω = m ω) ∨ (A ω = true ∧ af ω = sc6T β)) →
      sc6X β ≤ ∑ ω, dist.prob ω * af ω →
      J = ∑ ω, dist.prob ω * phiCap (m ω) →
      J ≤ sc6Rc β + s →
      (1 / 2 : ℝ) * sc1W ^ 2 * (11 / 15) ^ 2 ≤ ∑ ω : Ω with A ω = false, dist.prob ω) ∧
    (∀ (β Δ_P lam : ℝ), 0 < β → β ≤ 1 / 10 → 0 ≤ Δ_P → Δ_P ≤ 1 / 64 →
      β ≤ lam → lam ≤ 1 →
      let w_plus := sc1W + ((sc6Z β) ^ 2 * Δ_P + (max 0 (sc6Z β - lam)) ^ 2) / ((sc6Z β) ^ 2 - β ^ 2)
      (sc1W ≤ w_plus ∧ w_plus ≤ sc1W + 5 / 28 ∧ w_plus < 1) ∧
      (13 / 9 : ℝ) * β ^ 2 > sc6U β) :=
  ⟨sc6_part1_multiplier, sc6_part2_stop_mass, sc6_part3_panel⟩

/-- **SC6a**: Clean known-frame additional rate `ε_c(β) > 0` at `z = 4β/3` over the
unrestricted tangent intercept and its vanishing-TC limit `ε_c(β) / Φ(β) → 4 w / 225`. -/
theorem sc6a_vanishing_tc_construction (x_t : ℝ → ℝ)
    (hxt_bounds : ∀ β ∈ Set.Ioc (0 : ℝ) (1 / 10), β < x_t β ∧ x_t β < sc6Z β)
    (hxt_tan : ∀ β ∈ Set.Ioc (0 : ℝ) (1 / 10),
      (x_t β - sc6T β) * phiCapDeriv (x_t β) = phiCap (x_t β)) :
    (∀ β ∈ Set.Ioc (0 : ℝ) (1 / 10),
      0 < sc1W * (phiCap (sc6Z β) - (sc6Z β - sc6T β) * phiCapDeriv (x_t β)) ∧
      |x_t β - 2 * sc6T β| ≤ (128 / 27 : ℝ) * β ^ 3) ∧
    Filter.Tendsto
      (fun β => sc1W * (phiCap (sc6Z β) - (sc6Z β - sc6T β) * phiCapDeriv (x_t β)) / phiCap β)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * sc1W / 225)) := by
  have hpart1 : ∀ β ∈ Set.Ioc (0 : ℝ) (1 / 10),
      0 < sc1W * (phiCap (sc6Z β) - (sc6Z β - sc6T β) * phiCapDeriv (x_t β)) ∧
      |x_t β - 2 * sc6T β| ≤ (128 / 27 : ℝ) * β ^ 3 := by
    intro β hβ
    have hxt := hxt_bounds β hβ
    have htan := hxt_tan β hβ
    have hβ0 : 0 < β := hβ.1
    have hxt0 : 0 ≤ x_t β := by linarith [hxt.1]
    have hz1 : sc6Z β ≤ 2 / 15 := by unfold sc6Z; linarith [hβ.2]
    have hxt_lt1 : x_t β < 1 := by linarith [hxt.2, hz1]
    have htan_pos : 0 < sc1W * (phiCap (sc6Z β) - (sc6Z β - sc6T β) * phiCapDeriv (x_t β)) := by
      have hcomb : phiCap (x_t β) + phiCapDeriv (x_t β) * (sc6Z β - x_t β) +
          (1 / 2 : ℝ) * (sc6Z β - x_t β) ^ 2 ≤ phiCap (sc6Z β) :=
        phiCap_quadratic_lower (by linarith) hxt_lt1 (by unfold sc6Z; linarith) (by linarith)
      have hsq : 0 < (1 / 2 : ℝ) * (sc6Z β - x_t β) ^ 2 := by
        have : 0 < sc6Z β - x_t β := sub_pos.mpr hxt.2
        positivity
      have hw : 0 < sc1W := by unfold sc1W; norm_num
      have htan' : (sc6Z β - sc6T β) * phiCapDeriv (x_t β) =
          phiCap (x_t β) + phiCapDeriv (x_t β) * (sc6Z β - x_t β) := by
        linarith [htan]
      exact mul_pos hw (by linarith [hcomb, hsq, htan'])
    have hbd := phiCap_and_deriv_bounds hxt0 hxt_lt1
    have ht_lt : sc6T β < x_t β := by dsimp only [sc6T]; linarith [hxt.1]
    have hxt_lo_step : 2 * sc6T β - (x_t β) ^ 3 ≤ x_t β := by
      have h1 : (x_t β) ^ 2 / 2 ≤ (x_t β - sc6T β) * x_t β / (1 - (x_t β) ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hbd.2.1 (sub_nonneg.mpr ht_lt.le)
        rw [← mul_div_assoc] at hmul
        linarith [hbd.2.2.1, htan]
      have h1mx : 0 < 1 - (x_t β) ^ 2 := by nlinarith
      have h2 := (le_div_iff₀ h1mx).mp h1
      have h3 : (x_t β * (1 - (x_t β) ^ 2)) * x_t β ≤ (2 * (x_t β - sc6T β)) * x_t β := by
        linarith
      have h4 : x_t β * (1 - (x_t β) ^ 2) ≤ 2 * (x_t β - sc6T β) :=
        le_of_mul_le_mul_right h3 (by linarith [hxt.1, hβ0])
      linarith
    have hxt_hi_step : x_t β - 2 * sc6T β ≤ 2 * (x_t β) ^ 3 := by
      have h1 : (x_t β - sc6T β) * x_t β ≤ (x_t β) ^ 2 / (2 * (1 - (x_t β) ^ 2)) := by
        have hmul := mul_le_mul_of_nonneg_left hbd.1 (sub_nonneg.mpr ht_lt.le)
        linarith [hbd.2.2.2, htan]
      have h1mx : 0 < 1 - (x_t β) ^ 2 := by nlinarith
      have h2 : 2 * (x_t β - sc6T β) * x_t β * (1 - (x_t β) ^ 2) ≤ (x_t β) ^ 2 := by
        have hle := (le_div_iff₀ (by linarith : 0 < 2 * (1 - (x_t β) ^ 2))).mp h1
        linarith
      have h3' : (2 * (x_t β - sc6T β) * (1 - (x_t β) ^ 2)) * x_t β ≤ x_t β * x_t β := by
        linarith
      have h3 : 2 * (x_t β - sc6T β) * (1 - (x_t β) ^ 2) ≤ x_t β :=
        le_of_mul_le_mul_right h3' (by linarith [hxt.1, hβ0])
      have h4 : x_t β - 2 * sc6T β ≤ 2 * (x_t β - sc6T β) * (x_t β) ^ 2 := by linarith
      have h5 : x_t β - sc6T β ≤ x_t β := by dsimp only [sc6T]; linarith
      nlinarith [sq_nonneg (x_t β)]
    have hcub : (x_t β) ^ 3 ≤ (64 / 27 : ℝ) * β ^ 3 := by
      have hz_eq : sc6Z β = (4 / 3 : ℝ) * β := by unfold sc6Z; ring
      have hle : x_t β ≤ (4 / 3 : ℝ) * β := by linarith [hxt.2, hz_eq]
      have hc : (x_t β) ^ 3 ≤ ((4 / 3 : ℝ) * β) ^ 3 := pow_le_pow_left₀ hxt0 hle 3
      linarith [show ((4 / 3 : ℝ) * β) ^ 3 = (64 / 27 : ℝ) * β ^ 3 by ring]
    have habs : |x_t β - 2 * sc6T β| ≤ (128 / 27 : ℝ) * β ^ 3 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨htan_pos, habs⟩
  refine ⟨hpart1, ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min (1 / 10 : ℝ) (Real.sqrt (ε / 4)),
    lt_min (by norm_num) (Real.sqrt_pos.mpr (by linarith)), ?_⟩
  intro β hβ_pos hdist
  have hβ_lt_min : β < min (1 / 10 : ℝ) (Real.sqrt (ε / 4)) := by
    have h1 : |β - 0| < min (1 / 10 : ℝ) (Real.sqrt (ε / 4)) := by
      simpa [Real.dist_eq] using hdist
    have hpos : 0 < β := hβ_pos
    rwa [sub_zero, abs_of_pos hpos] at h1
  have hβ0 : 0 < β := hβ_pos
  have hβ_le : β ≤ 1 / 10 := le_trans hβ_lt_min.le (min_le_left _ _)
  have hβ_lt_sqrt : β < Real.sqrt (ε / 4) := lt_of_lt_of_le hβ_lt_min (min_le_right _ _)
  have hβ_mem : β ∈ Set.Ioc (0 : ℝ) (1 / 10) := ⟨hβ0, hβ_le⟩
  have hxt := hxt_bounds β hβ_mem
  have habs_xt := (hpart1 β hβ_mem).2
  have hz_pos : 0 < sc6Z β := by unfold sc6Z; linarith only [hβ0]
  have hz_le : sc6Z β ≤ 2 / 15 := by unfold sc6Z; linarith only [hβ_le]
  have hbd_z := phiCap_and_deriv_bounds (v := sc6Z β) hz_pos.le (by linarith only [hz_le])
  have hbd_x := phiCap_and_deriv_bounds (v := x_t β) (by linarith only [hxt.1, hβ0]) (by linarith only [hxt.2, hz_le])
  have hbd_b := phiCap_and_deriv_bounds (v := β) hβ0.le (by linarith only [hβ_le])
  have hphi_z_err : |phiCap (sc6Z β) - (sc6Z β) ^ 2 / 2| ≤ 4 * β ^ 4 := by
    have h1 : 0 ≤ phiCap (sc6Z β) - (sc6Z β) ^ 2 / 2 := by linarith only [hbd_z.2.2.1]
    have hz2_ub : (sc6Z β) ^ 2 ≤ (2 / 15 : ℝ) ^ 2 := pow_le_pow_left₀ hz_pos.le hz_le 2
    have hb4 : 0 ≤ β ^ 4 := pow_nonneg hβ0.le 4
    have h2 : phiCap (sc6Z β) - (sc6Z β) ^ 2 / 2 ≤ (sc6Z β) ^ 4 / (2 * (1 - (sc6Z β) ^ 2)) := by
      have hpos : 0 < 1 - (sc6Z β) ^ 2 := by linarith only [hz2_ub]
      have halg : (sc6Z β) ^ 2 / (2 * (1 - (sc6Z β) ^ 2)) - (sc6Z β) ^ 2 / 2 =
          (sc6Z β) ^ 4 / (2 * (1 - (sc6Z β) ^ 2)) := by
        field_simp [hpos.ne']
        ring
      linarith only [hbd_z.2.2.2, halg]
    have h3 : (sc6Z β) ^ 4 / (2 * (1 - (sc6Z β) ^ 2)) ≤ 4 * β ^ 4 := by
      have hpos : 1 / 2 ≤ 1 - (sc6Z β) ^ 2 := by linarith only [hz2_ub]
      have hz4 : (sc6Z β) ^ 4 = (256 / 81 : ℝ) * β ^ 4 := by unfold sc6Z; ring
      have hnum : (sc6Z β) ^ 4 ≤ 4 * β ^ 4 := by linarith only [hz4, hb4]
      have hden1 : (1 : ℝ) ≤ 2 * (1 - (sc6Z β) ^ 2) := by linarith only [hpos]
      have hrhs : 4 * β ^ 4 ≤ 4 * β ^ 4 * (2 * (1 - (sc6Z β) ^ 2)) :=
        le_mul_of_one_le_right (by linarith only [hb4]) hden1
      rw [div_le_iff₀ (by linarith only [hpos])]
      linarith only [hnum, hrhs]
    exact abs_le.mpr ⟨by linarith only [h1, hb4], by linarith only [h2, h3]⟩
  have hd_x_err : |phiCapDeriv (x_t β) - 2 * sc6T β| ≤ 10 * β ^ 3 := by
    have hx_pos : 0 < x_t β := by linarith only [hxt.1, hβ0]
    have hx_lt2 : x_t β < 2 / 15 := by linarith only [hxt.2, hz_le]
    have hx2_le : (x_t β) ^ 2 ≤ (2 / 15 : ℝ) ^ 2 := pow_le_pow_left₀ hx_pos.le hx_lt2.le 2
    have hpos_half : 1 / 2 ≤ 1 - (x_t β) ^ 2 := by linarith only [hx2_le]
    have hpos : 0 < 1 - (x_t β) ^ 2 := by linarith only [hpos_half]
    have hb3 : 0 ≤ β ^ 3 := pow_nonneg hβ0.le 3
    have h1 : 0 ≤ phiCapDeriv (x_t β) - x_t β := by linarith only [hbd_x.1]
    have h2 : phiCapDeriv (x_t β) - x_t β ≤ (x_t β) ^ 3 / (1 - (x_t β) ^ 2) := by
      have halg : x_t β / (1 - (x_t β) ^ 2) - x_t β = (x_t β) ^ 3 / (1 - (x_t β) ^ 2) := by
        field_simp [hpos.ne']
        ring
      linarith only [hbd_x.2.1, halg]
    have h3 : (x_t β) ^ 3 / (1 - (x_t β) ^ 2) ≤ 5 * β ^ 3 := by
      have hxle : x_t β ≤ (4 / 3 : ℝ) * β := by unfold sc6Z at hxt; linarith only [hxt.2]
      have hc : (x_t β) ^ 3 ≤ ((4 / 3 : ℝ) * β) ^ 3 := pow_le_pow_left₀ hx_pos.le hxle 3
      have h64 : ((4 / 3 : ℝ) * β) ^ 3 = (64 / 27 : ℝ) * β ^ 3 := by ring
      have hnum : (x_t β) ^ 3 ≤ 5 / 2 * β ^ 3 := by linarith only [hc, h64, hb3]
      have hrhs : 5 / 2 * β ^ 3 ≤ 5 * β ^ 3 * (1 - (x_t β) ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hpos_half (by linarith only [hb3] : 0 ≤ 5 * β ^ 3)
        linarith only [hmul]
      rw [div_le_iff₀ hpos]
      linarith only [hnum, hrhs]
    have habs1 : |phiCapDeriv (x_t β) - x_t β| ≤ 5 * β ^ 3 :=
      abs_le.mpr ⟨by linarith only [h1, hb3], by linarith only [h2, h3]⟩
    have htri := abs_add_le (phiCapDeriv (x_t β) - x_t β) (x_t β - 2 * sc6T β)
    have hid : phiCapDeriv (x_t β) - x_t β + (x_t β - 2 * sc6T β) = phiCapDeriv (x_t β) - 2 * sc6T β := by
      ring
    rw [hid] at htri
    have h128 : (128 / 27 : ℝ) * β ^ 3 ≤ 5 * β ^ 3 :=
      mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hβ0.le 3)
    linarith only [habs_xt, habs1, htri, h128]
  have hnum_err :
      |sc1W * (phiCap (sc6Z β) - (sc6Z β - sc6T β) * phiCapDeriv (x_t β)) -
        (2 * sc1W / 225) * β ^ 2| ≤ 12 * sc1W * β ^ 4 := by
    have hid_alg : (sc6Z β) ^ 2 / 2 - (sc6Z β - sc6T β) * (2 * sc6T β) = (2 / 225 : ℝ) * β ^ 2 := by
      unfold sc6Z sc6T; ring
    have hdiff_eq :
        sc1W * (phiCap (sc6Z β) - (sc6Z β - sc6T β) * phiCapDeriv (x_t β)) -
          (2 * sc1W / 225) * β ^ 2 =
          sc1W * ((phiCap (sc6Z β) - (sc6Z β) ^ 2 / 2) -
            (sc6Z β - sc6T β) * (phiCapDeriv (x_t β) - 2 * sc6T β)) := by
      have : (2 * sc1W / 225) * β ^ 2 = sc1W * ((2 / 225 : ℝ) * β ^ 2) := by ring
      rw [this, ← hid_alg]
      ring
    rw [hdiff_eq, abs_mul]
    have hw_pos : 0 ≤ sc1W := by unfold sc1W; norm_num
    rw [abs_of_nonneg hw_pos]
    have hzt : sc6Z β - sc6T β = (11 / 15 : ℝ) * β := by unfold sc6Z sc6T; ring
    have htri := abs_sub (phiCap (sc6Z β) - (sc6Z β) ^ 2 / 2)
      ((sc6Z β - sc6T β) * (phiCapDeriv (x_t β) - 2 * sc6T β))
    have hprod : |(sc6Z β - sc6T β) * (phiCapDeriv (x_t β) - 2 * sc6T β)| ≤ 8 * β ^ 4 := by
      rw [abs_mul, hzt, abs_of_nonneg (by linarith only [hβ0])]
      have hmul := mul_le_mul_of_nonneg_left hd_x_err (by linarith only [hβ0] : 0 ≤ (11 / 15 : ℝ) * β)
      have hb4 : 0 ≤ β ^ 4 := pow_nonneg hβ0.le 4
      have hid : (11 / 15 : ℝ) * β * (10 * β ^ 3) = (22 / 3 : ℝ) * β ^ 4 := by ring
      linarith only [hmul, hb4, hid]
    have h_in :
        |(phiCap (sc6Z β) - (sc6Z β) ^ 2 / 2) -
          (sc6Z β - sc6T β) * (phiCapDeriv (x_t β) - 2 * sc6T β)| ≤ 12 * β ^ 4 := by
      linarith only [hphi_z_err, htri, hprod]
    have h12 := mul_le_mul_of_nonneg_left h_in hw_pos
    have hid12 : sc1W * (12 * β ^ 4) = 12 * sc1W * β ^ 4 := by ring
    linarith only [h12, hid12]
  have hden_err : |phiCap β - β ^ 2 / 2| ≤ β ^ 4 := by
    have h1 : 0 ≤ phiCap β - β ^ 2 / 2 := by linarith only [hbd_b.2.2.1]
    have hb2_le : β ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hβ0.le hβ_le 2
    have hb4 : 0 ≤ β ^ 4 := pow_nonneg hβ0.le 4
    have h2 : phiCap β - β ^ 2 / 2 ≤ β ^ 4 / (2 * (1 - β ^ 2)) := by
      have hpos : 0 < 1 - β ^ 2 := by linarith only [hb2_le]
      have halg : β ^ 2 / (2 * (1 - β ^ 2)) - β ^ 2 / 2 = β ^ 4 / (2 * (1 - β ^ 2)) := by
        field_simp [hpos.ne']
        ring
      linarith only [hbd_b.2.2.2, halg]
    have h3 : β ^ 4 / (2 * (1 - β ^ 2)) ≤ β ^ 4 := by
      have hpos : 1 / 2 ≤ 1 - β ^ 2 := by linarith only [hb2_le]
      have hrhs : β ^ 4 ≤ β ^ 4 * (2 * (1 - β ^ 2)) :=
        le_mul_of_one_le_right hb4 (by linarith only [hpos])
      rw [div_le_iff₀ (by linarith only [hpos])]
      exact hrhs
    exact abs_le.mpr ⟨by linarith only [h1, hb4], by linarith only [h2, h3]⟩
  have hphi_b_pos : 0 < phiCap β := by
    have h0 : 0 < β ^ 2 / 2 := div_pos (sq_pos_of_pos hβ0) (by norm_num)
    linarith only [hbd_b.2.2.1, h0]
  have hratio_err :
      |sc1W * (phiCap (sc6Z β) - (sc6Z β - sc6T β) * phiCapDeriv (x_t β)) / phiCap β -
        4 * sc1W / 225| < ε := by
    have heq :
        sc1W * (phiCap (sc6Z β) - (sc6Z β - sc6T β) * phiCapDeriv (x_t β)) / phiCap β -
          4 * sc1W / 225 =
          (sc1W * (phiCap (sc6Z β) - (sc6Z β - sc6T β) * phiCapDeriv (x_t β)) -
            (2 * sc1W / 225) * β ^ 2 - (4 * sc1W / 225) * (phiCap β - β ^ 2 / 2)) / phiCap β := by
      field_simp [hphi_b_pos.ne']
      ring
    rw [heq, abs_div, abs_of_pos hphi_b_pos]
    have hnum_tot :
        |sc1W * (phiCap (sc6Z β) - (sc6Z β - sc6T β) * phiCapDeriv (x_t β)) -
          (2 * sc1W / 225) * β ^ 2 - (4 * sc1W / 225) * (phiCap β - β ^ 2 / 2)| ≤ β ^ 4 := by
      have htri := abs_sub
        (sc1W * (phiCap (sc6Z β) - (sc6Z β - sc6T β) * phiCapDeriv (x_t β)) - (2 * sc1W / 225) * β ^ 2)
        ((4 * sc1W / 225) * (phiCap β - β ^ 2 / 2))
      have hmul2 : |(4 * sc1W / 225) * (phiCap β - β ^ 2 / 2)| ≤ (4 * sc1W / 225) * β ^ 4 := by
        rw [abs_mul, abs_of_nonneg (by unfold sc1W; norm_num)]
        exact mul_le_mul_of_nonneg_left hden_err (by unfold sc1W; norm_num)
      have hcoeff_sum : 12 * sc1W + 4 * sc1W / 225 ≤ 1 := by unfold sc1W; norm_num
      have hb4_nn : 0 ≤ β ^ 4 := pow_nonneg hβ0.le 4
      have hm_coeff := mul_le_mul_of_nonneg_right hcoeff_sum hb4_nn
      have hid_c : (12 * sc1W + 4 * sc1W / 225) * β ^ 4 = 12 * sc1W * β ^ 4 + (4 * sc1W / 225) * β ^ 4 := by ring
      linarith only [hnum_err, htri, hmul2, hm_coeff, hid_c]
    have hdiv_le :
        |sc1W * (phiCap (sc6Z β) - (sc6Z β - sc6T β) * phiCapDeriv (x_t β)) -
          (2 * sc1W / 225) * β ^ 2 - (4 * sc1W / 225) * (phiCap β - β ^ 2 / 2)| / phiCap β ≤
          2 * β ^ 2 := by
      rw [div_le_iff₀ hphi_b_pos]
      have h2b2 : β ^ 4 = (2 * β ^ 2) * (β ^ 2 / 2) := by ring
      have hmul := mul_le_mul_of_nonneg_left hbd_b.2.2.1 (by linarith only [sq_nonneg β] : 0 ≤ 2 * β ^ 2)
      linarith only [hnum_tot, h2b2, hmul]
    have hb2_lt : β ^ 2 < ε / 4 := by
      have hsq_lt : β ^ 2 < (Real.sqrt (ε / 4)) ^ 2 :=
        pow_lt_pow_left₀ hβ_lt_sqrt hβ0.le (by norm_num)
      rwa [Real.sq_sqrt (by linarith only [hε])] at hsq_lt
    linarith only [hdiv_le, hb2_lt, hε]
  simpa [Real.dist_eq] using hratio_err

private lemma clippedQuadGain_sqrt_mixed_step (lam a b u v w : ℝ)
    (hlam : 0 ≤ lam) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hw0 : 0 ≤ w)
    (hw2 : w ^ 2 = a * u ^ 2 + b * v ^ 2) (hul : u ≤ lam) (hlv : lam < v) (hwl : lam < w) :
    a * u ^ 2 + b * (2 * lam * v - lam ^ 2) ≤ 2 * lam * w - lam ^ 2 := by
  set S : ℝ := a * (u ^ 2 + lam ^ 2) + 2 * b * lam * v
  have hS_eq : a * u ^ 2 + b * (2 * lam * v - lam ^ 2) + lam ^ 2 = S := by
    calc a * u ^ 2 + b * (2 * lam * v - lam ^ 2) + lam ^ 2
        = a * u ^ 2 + b * (2 * lam * v - lam ^ 2) + (a + b) * lam ^ 2 := by rw [hab, one_mul]
      _ = S := by ring
  have hS_nn : 0 ≤ S := by positivity
  have hw_gt_lam : lam ^ 2 < w ^ 2 := by nlinarith
  have hbv_gap : lam ^ 2 - u ^ 2 < b * (v ^ 2 - u ^ 2) := by
    rw [hw2] at hw_gt_lam
    have hid : b * (v ^ 2 - u ^ 2) - (lam ^ 2 - u ^ 2) = a * u ^ 2 + b * v ^ 2 - lam ^ 2 := by
      have hba : b = 1 - a := by linarith
      rw [hba]
      ring
    linarith [hid, hw_gt_lam]
  have hpoly : (v ^ 2 - u ^ 2) * (lam ^ 2 - u ^ 2) ≤ (2 * lam * v - u ^ 2 - lam ^ 2) ^ 2 := by
    have hid : (2 * lam * v - u ^ 2 - lam ^ 2) ^ 2 - (v ^ 2 - u ^ 2) * (lam ^ 2 - u ^ 2) =
        2 * lam * (lam ^ 2 - u ^ 2) * (v - lam) + (3 * lam ^ 2 + u ^ 2) * (v - lam) ^ 2 := by
      ring
    have h1 : 0 ≤ lam ^ 2 - u ^ 2 := by nlinarith
    have h2 : 0 ≤ v - lam := by linarith
    have hp : 0 ≤ 2 * lam * (lam ^ 2 - u ^ 2) * (v - lam) + (3 * lam ^ 2 + u ^ 2) * (v - lam) ^ 2 := by
      positivity
    linarith [hid, hp]
  have hb_mul : (lam ^ 2 - u ^ 2) ^ 2 ≤ b * (2 * lam * v - u ^ 2 - lam ^ 2) ^ 2 := by
    have hnn : 0 ≤ lam ^ 2 - u ^ 2 := by nlinarith
    have h1 : (lam ^ 2 - u ^ 2) ^ 2 ≤ b * (v ^ 2 - u ^ 2) * (lam ^ 2 - u ^ 2) := by
      calc (lam ^ 2 - u ^ 2) ^ 2
          = (lam ^ 2 - u ^ 2) * (lam ^ 2 - u ^ 2) := by ring
        _ ≤ b * (v ^ 2 - u ^ 2) * (lam ^ 2 - u ^ 2) :=
            mul_le_mul_of_nonneg_right hbv_gap.le hnn
    have h2 : b * (v ^ 2 - u ^ 2) * (lam ^ 2 - u ^ 2) ≤ b * (2 * lam * v - u ^ 2 - lam ^ 2) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hpoly hb
      linarith [hmul, show b * ((v ^ 2 - u ^ 2) * (lam ^ 2 - u ^ 2)) =
        b * (v ^ 2 - u ^ 2) * (lam ^ 2 - u ^ 2) by ring]
    exact le_trans h1 h2
  have hS2_le : S ^ 2 ≤ 4 * lam ^ 2 * w ^ 2 := by
    have hid2 : 4 * lam ^ 2 * w ^ 2 - S ^ 2 =
        a * (b * (2 * lam * v - u ^ 2 - lam ^ 2) ^ 2 - (lam ^ 2 - u ^ 2) ^ 2) := by
      rw [hw2]
      have ha_eq : a = 1 - b := by linarith
      dsimp [S]
      rw [ha_eq]
      ring
    linarith [mul_nonneg ha (sub_nonneg.mpr hb_mul), hid2]
  have hS_le_2lw : S ≤ 2 * lam * w := by
    have h2lw : 0 ≤ 2 * lam * w := by positivity
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) h2lw
      (by linarith [hS2_le, show (2 * lam * w) ^ 2 = 4 * lam ^ 2 * w ^ 2 by ring])
  linarith [hS_eq]

end KnownFrameAndVanishingTC

/-! ## Section 4: SC7–SC7b & FI1–FI5 (Full Feasible Range, Free Interleaving & Separation) -/

section FullRangeAndFreeInterleaving

/-- `h_λ(b)` is monotone nondecreasing and convex on `[0, ∞)`, while `y ↦ h_λ(√y)` is
monotone nondecreasing and concave on `[0, ∞)`. -/
lemma clippedQuadGain_mono_convex_and_sqrt_concave {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ b₁ b₂ : ℝ, 0 ≤ b₁ → b₁ ≤ b₂ → clippedQuadGain lam b₁ ≤ clippedQuadGain lam b₂) ∧
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (clippedQuadGain lam) ∧
    (∀ y₁ y₂ : ℝ, 0 ≤ y₁ → y₁ ≤ y₂ →
      clippedQuadGain lam (Real.sqrt y₁) ≤ clippedQuadGain lam (Real.sqrt y₂)) ∧
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun y => clippedQuadGain lam (Real.sqrt y)) := by
  have hge_lin : ∀ t : ℝ, 0 ≤ t → 2 * lam * t - lam ^ 2 ≤ clippedQuadGain lam t := by
    intro t ht
    unfold clippedQuadGain
    rw [abs_of_nonneg ht]
    rcases le_or_gt t lam with htl | hlt
    · rw [max_eq_left (sub_nonpos.mpr htl), zero_pow (by norm_num), sub_zero]
      nlinarith [sq_nonneg (t - lam)]
    · rw [max_eq_right (sub_pos.mpr hlt).le]
      linarith [show t ^ 2 - (t - lam) ^ 2 = 2 * lam * t - lam ^ 2 by ring]
  have hle_sq : ∀ t : ℝ, clippedQuadGain lam t ≤ t ^ 2 := by
    intro t
    unfold clippedQuadGain
    linarith [sq_nonneg (max 0 (|t| - lam))]
  have hmono_b : ∀ b₁ b₂ : ℝ, 0 ≤ b₁ → b₁ ≤ b₂ → clippedQuadGain lam b₁ ≤ clippedQuadGain lam b₂ := by
    intro b₁ b₂ hb₁ hb₁₂
    unfold clippedQuadGain
    rw [abs_of_nonneg hb₁, abs_of_nonneg (le_trans hb₁ hb₁₂)]
    rcases le_or_gt b₁ lam with h1 | h1
    · rw [max_eq_left (sub_nonpos.mpr h1), zero_pow (by norm_num), sub_zero]
      rcases le_or_gt b₂ lam with h2 | h2
      · rw [max_eq_left (sub_nonpos.mpr h2), zero_pow (by norm_num), sub_zero]
        nlinarith
      · rw [max_eq_right (sub_pos.mpr h2).le]
        have heq : b₂ ^ 2 - (b₂ - lam) ^ 2 = 2 * lam * b₂ - lam ^ 2 := by ring
        rw [heq]
        nlinarith [sq_nonneg (b₁ - lam)]
    · rw [max_eq_right (sub_pos.mpr h1).le, max_eq_right (by linarith)]
      have heq1 : b₁ ^ 2 - (b₁ - lam) ^ 2 = 2 * lam * b₁ - lam ^ 2 := by ring
      have heq2 : b₂ ^ 2 - (b₂ - lam) ^ 2 = 2 * lam * b₂ - lam ^ 2 := by ring
      rw [heq1, heq2]
      nlinarith
  have hconv_b : ConvexOn ℝ (Set.Ici (0 : ℝ)) (clippedQuadGain lam) := by
    refine ⟨convex_Ici (0 : ℝ), ?_⟩
    intro x hx y hy a b ha hb hab
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 ≤ y := hy
    have hcomb_nn : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
    simp only [smul_eq_mul]
    rcases le_or_gt (a * x + b * y) lam with hcle | hclt
    · unfold clippedQuadGain
      rw [abs_of_nonneg hcomb_nn, max_eq_left (sub_nonpos.mpr hcle), zero_pow (by norm_num), sub_zero]
      rcases le_or_gt x lam with hxl | hlx
      · rcases le_or_gt y lam with hyl | hly
        · rw [abs_of_nonneg hx0, max_eq_left (sub_nonpos.mpr hxl),
            abs_of_nonneg hy0, max_eq_left (sub_nonpos.mpr hyl), zero_pow (by norm_num), sub_zero, sub_zero]
          have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
            calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
                = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
              _ = a * b * (x - y) ^ 2 := by ring
          linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
        · rw [abs_of_nonneg hx0, max_eq_left (sub_nonpos.mpr hxl), zero_pow (by norm_num), sub_zero,
            abs_of_nonneg hy0, max_eq_right (sub_pos.mpr hly).le]
          have hgap : b * (y - lam) ≤ a * (lam - x) := by nlinarith
          have hayx : y - lam ≤ a * (y - x) := by nlinarith
          have ha1 : a ≤ 1 := by linarith
          have ha_sq : (y - lam) ^ 2 ≤ a * (y - x) ^ 2 := by
            have h1 : (y - lam) ^ 2 ≤ (a * (y - x)) ^ 2 := by nlinarith [sub_pos.mpr hly]
            have ha2 : a ^ 2 ≤ a := by nlinarith
            have h2 : a ^ 2 * (y - x) ^ 2 ≤ a * (y - x) ^ 2 :=
              mul_le_mul_of_nonneg_right ha2 (sq_nonneg (y - x))
            nlinarith
          have hdiff : a * x ^ 2 + b * (y ^ 2 - (y - lam) ^ 2) - (a * x + b * y) ^ 2 =
              b * (a * (y - x) ^ 2 - (y - lam) ^ 2) := by
            have ha_eq : a = 1 - b := by linarith
            rw [ha_eq]
            ring
          linarith [mul_nonneg hb (sub_nonneg.mpr ha_sq)]
      · rcases le_or_gt y lam with hyl | hly
        · rw [abs_of_nonneg hx0, max_eq_right (sub_pos.mpr hlx).le,
            abs_of_nonneg hy0, max_eq_left (sub_nonpos.mpr hyl), zero_pow (by norm_num), sub_zero]
          have hgap : a * (x - lam) ≤ b * (lam - y) := by nlinarith
          have hbxy : x - lam ≤ b * (x - y) := by nlinarith
          have hb1 : b ≤ 1 := by linarith
          have hb_sq : (x - lam) ^ 2 ≤ b * (x - y) ^ 2 := by
            have h1 : (x - lam) ^ 2 ≤ (b * (x - y)) ^ 2 := by nlinarith [sub_pos.mpr hlx]
            have hb2 : b ^ 2 ≤ b := by nlinarith
            have h2 : b ^ 2 * (x - y) ^ 2 ≤ b * (x - y) ^ 2 :=
              mul_le_mul_of_nonneg_right hb2 (sq_nonneg (x - y))
            nlinarith
          have hdiff : a * (x ^ 2 - (x - lam) ^ 2) + b * y ^ 2 - (a * x + b * y) ^ 2 =
              a * (b * (x - y) ^ 2 - (x - lam) ^ 2) := by
            have ha_eq : a = 1 - b := by linarith
            rw [ha_eq]
            ring
          linarith [mul_nonneg ha (sub_nonneg.mpr hb_sq)]
        · exfalso
          have hpos : 0 < a * (x - lam) + b * (y - lam) := by
            rcases eq_or_lt_of_le ha with rfl | ha_pos
            · have hb1 : b = 1 := by linarith
              rw [hb1]; linarith
            · have h1 : 0 < a * (x - lam) := mul_pos ha_pos (by linarith)
              have h2 : 0 ≤ b * (y - lam) := mul_nonneg hb (by linarith)
              linarith
          have hid : a * x + b * y - lam = a * (x - lam) + b * (y - lam) := by
            calc a * x + b * y - lam = a * x + b * y - (a + b) * lam := by rw [hab, one_mul]
              _ = a * (x - lam) + b * (y - lam) := by ring
          linarith
    · have hc_val : clippedQuadGain lam (a * x + b * y) = 2 * lam * (a * x + b * y) - lam ^ 2 := by
        unfold clippedQuadGain
        rw [abs_of_nonneg hcomb_nn, max_eq_right (sub_pos.mpr hclt).le]
        ring
      rw [hc_val]
      have hid : 2 * lam * (a * x + b * y) - lam ^ 2 =
          a * (2 * lam * x - lam ^ 2) + b * (2 * lam * y - lam ^ 2) := by
        calc 2 * lam * (a * x + b * y) - lam ^ 2
            = 2 * lam * (a * x + b * y) - (a + b) * lam ^ 2 := by rw [hab, one_mul]
          _ = a * (2 * lam * x - lam ^ 2) + b * (2 * lam * y - lam ^ 2) := by ring
      rw [hid]
      exact add_le_add (mul_le_mul_of_nonneg_left (hge_lin x hx0) ha)
        (mul_le_mul_of_nonneg_left (hge_lin y hy0) hb)
  have hmono_sqrt : ∀ y₁ y₂ : ℝ, 0 ≤ y₁ → y₁ ≤ y₂ →
      clippedQuadGain lam (Real.sqrt y₁) ≤ clippedQuadGain lam (Real.sqrt y₂) := by
    intro y₁ y₂ _hy₁ hy₁₂
    exact hmono_b _ _ (Real.sqrt_nonneg y₁) (Real.sqrt_le_sqrt hy₁₂)
  have hconc_sqrt : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun y => clippedQuadGain lam (Real.sqrt y)) := by
    refine ⟨convex_Ici (0 : ℝ), ?_⟩
    intro x hx y hy a b ha hb hab
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 ≤ y := hy
    have hcomb_nn : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
    set u := Real.sqrt x
    set v := Real.sqrt y
    set w := Real.sqrt (a * x + b * y)
    have hu0 : 0 ≤ u := Real.sqrt_nonneg x
    have hv0 : 0 ≤ v := Real.sqrt_nonneg y
    have hw0 : 0 ≤ w := Real.sqrt_nonneg _
    have hu2 : u ^ 2 = x := Real.sq_sqrt hx0
    have hv2 : v ^ 2 = y := Real.sq_sqrt hy0
    have hw2 : w ^ 2 = a * u ^ 2 + b * v ^ 2 := by
      dsimp [w]
      rw [Real.sq_sqrt hcomb_nn, hu2, hv2]
    simp only [smul_eq_mul]
    rcases le_or_gt w lam with hwle | hwl
    · have hw_val : clippedQuadGain lam w = w ^ 2 := by
        unfold clippedQuadGain
        rw [abs_of_nonneg hw0, max_eq_left (sub_nonpos.mpr hwle), zero_pow (by norm_num), sub_zero]
      rw [hw_val, hw2]
      exact add_le_add (mul_le_mul_of_nonneg_left (hle_sq u) ha)
        (mul_le_mul_of_nonneg_left (hle_sq v) hb)
    · have hw_val : clippedQuadGain lam w = 2 * lam * w - lam ^ 2 := by
        unfold clippedQuadGain
        rw [abs_of_nonneg hw0, max_eq_right (sub_pos.mpr hwl).le]
        ring
      rw [hw_val]
      rcases le_or_gt u lam with hul | hlu
      · rcases le_or_gt v lam with hvl | hlv
        · exfalso
          have hu_sq : u ^ 2 ≤ lam ^ 2 := by nlinarith
          have hv_sq : v ^ 2 ≤ lam ^ 2 := by nlinarith
          have hw_sq : w ^ 2 ≤ lam ^ 2 := by rw [hw2]; nlinarith
          nlinarith
        · have hu_val : clippedQuadGain lam u = u ^ 2 := by
            unfold clippedQuadGain
            rw [abs_of_nonneg hu0, max_eq_left (sub_nonpos.mpr hul), zero_pow (by norm_num), sub_zero]
          have hv_val : clippedQuadGain lam v = 2 * lam * v - lam ^ 2 := by
            unfold clippedQuadGain
            rw [abs_of_nonneg hv0, max_eq_right (sub_pos.mpr hlv).le]
            ring
          rw [hu_val, hv_val]
          exact clippedQuadGain_sqrt_mixed_step lam a b u v w hlam ha hb hab hu0 hv0 hw0 hw2 hul hlv hwl
      · rcases le_or_gt v lam with hvl | hlv
        · have hv_val : clippedQuadGain lam v = v ^ 2 := by
            unfold clippedQuadGain
            rw [abs_of_nonneg hv0, max_eq_left (sub_nonpos.mpr hvl), zero_pow (by norm_num), sub_zero]
          have hu_val : clippedQuadGain lam u = 2 * lam * u - lam ^ 2 := by
            unfold clippedQuadGain
            rw [abs_of_nonneg hu0, max_eq_right (sub_pos.mpr hlu).le]
            ring
          rw [hu_val, hv_val]
          have hstep := clippedQuadGain_sqrt_mixed_step lam b a v u w hlam hb ha (by linarith [hab])
            hv0 hu0 hw0 (by linarith [hw2]) hvl hlu hwl
          linarith [hstep]
        · have hu_val : clippedQuadGain lam u = 2 * lam * u - lam ^ 2 := by
            unfold clippedQuadGain
            rw [abs_of_nonneg hu0, max_eq_right (sub_pos.mpr hlu).le]
            ring
          have hv_val : clippedQuadGain lam v = 2 * lam * v - lam ^ 2 := by
            unfold clippedQuadGain
            rw [abs_of_nonneg hv0, max_eq_right (sub_pos.mpr hlv).le]
            ring
          rw [hu_val, hv_val]
          have hsqrt_conc : a * u + b * v ≤ w := by
            have hsq : (a * u + b * v) ^ 2 ≤ w ^ 2 := by
              rw [hw2]
              have hid : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
                calc a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
                    = (a + b) * (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2 := by rw [hab, one_mul]
                  _ = a * b * (u - v) ^ 2 := by ring
              linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]
            nlinarith [add_nonneg (mul_nonneg ha hu0) (mul_nonneg hb hv0)]
          have hid : a * (2 * lam * u - lam ^ 2) + b * (2 * lam * v - lam ^ 2) =
              2 * lam * (a * u + b * v) - lam ^ 2 := by
            calc a * (2 * lam * u - lam ^ 2) + b * (2 * lam * v - lam ^ 2)
                = 2 * lam * (a * u + b * v) - (a + b) * lam ^ 2 := by ring
              _ = 2 * lam * (a * u + b * v) - lam ^ 2 := by rw [hab, one_mul]
          rw [hid]
          nlinarith
  exact ⟨hmono_b, hconv_b, hmono_sqrt, hconc_sqrt⟩

/-- Threshold amplitude `a_K` of SC7a. -/
noncomputable def sc7aAK (A_K u lam : ℝ) : ℝ :=
  (if Real.sqrt u ≤ lam then Real.sqrt u else (u + lam ^ 2) / (2 * lam)) / Real.sqrt A_K

/-- **SC7a**: Full-range weak-frame and short-radius lower bound `(a_K^2 - z^2)/2 ≤ J - R_c`
and no-panel construction sufficiency `E[h_λ(m V_P)] ≥ u` at `m = 6 a_K`. -/
theorem sc7a_weak_frame_short_radius_order :
    (∀ A_K u lam E_bf2 β z R_c J : ℝ,
      0 < A_K → 0 < lam → 0 ≤ u → 0 ≤ E_bf2 → 0 ≤ β → β ≤ z → z < 1 →
      R_c ≤ (z ^ 2 - β ^ 2) / 2 →
      E_bf2 ≤ β ^ 2 + 2 * J →
      u ≤ clippedQuadGain lam (Real.sqrt (A_K * E_bf2)) →
      (sc7aAK A_K u lam) ^ 2 ≤ E_bf2 ∧
      ((sc7aAK A_K u lam) ^ 2 - z ^ 2) / 2 ≤ J - R_c) ∧
    (∀ {Ω : Type*} [Fintype Ω] (dist : FinDist Ω)
      (V_P : Ω → ℝ) (A_K u lam : ℝ),
      0 < A_K → 0 < lam → 0 ≤ u →
      (∀ ω, 0 ≤ V_P ω) →
      (1 / 6 : ℝ) * Real.sqrt A_K ≤ ∑ ω, dist.prob ω * V_P ω →
      let m := 6 * sc7aAK A_K u lam
      0 ≤ m →
      u ≤ ∑ ω, dist.prob ω * clippedQuadGain lam (m * V_P ω)) := by
  refine ⟨?_, ?_⟩
  · intro A_K u lam E_bf2 β z R_c J hAK hlam hu hEbf2 _hβ _hz _hz1 hRc hE_J hu_le
    set y : ℝ := Real.sqrt (A_K * E_bf2)
    have hy0 : 0 ≤ y := Real.sqrt_nonneg _
    have hy2 : y ^ 2 = A_K * E_bf2 := Real.sq_sqrt (mul_nonneg hAK.le hEbf2)
    have hAK_sq : (Real.sqrt A_K) ^ 2 = A_K := Real.sq_sqrt hAK.le
    have haK_sq : (sc7aAK A_K u lam) ^ 2 ≤ E_bf2 := by
      unfold sc7aAK
      rw [div_pow, hAK_sq]
      rw [div_le_iff₀ hAK, mul_comm E_bf2 A_K, ← hy2]
      split_ifs with hle
      · have hsq_u : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt hu
        rw [hsq_u]
        unfold clippedQuadGain at hu_le
        rw [abs_of_nonneg hy0] at hu_le
        have : y ^ 2 - (max 0 (y - lam)) ^ 2 ≤ y ^ 2 := sub_le_self _ (sq_nonneg _)
        linarith
      · have hlt : lam < Real.sqrt u := lt_of_not_ge hle
        have hlam_sq_lt : lam ^ 2 < u := by
          have : lam ^ 2 < (Real.sqrt u) ^ 2 := by nlinarith
          rwa [Real.sq_sqrt hu] at this
        have hy_gt_lam : lam < y := by
          by_contra hyle
          have hy_le_lam : y ≤ lam := le_of_not_gt hyle
          unfold clippedQuadGain at hu_le
          rw [abs_of_nonneg hy0, max_eq_left (sub_nonpos.mpr hy_le_lam), zero_pow (by norm_num), sub_zero] at hu_le
          have : y ^ 2 ≤ lam ^ 2 := by nlinarith
          linarith
        unfold clippedQuadGain at hu_le
        rw [abs_of_nonneg hy0, max_eq_right (sub_pos.mpr hy_gt_lam).le] at hu_le
        have heq : y ^ 2 - (y - lam) ^ 2 = 2 * lam * y - lam ^ 2 := by ring
        rw [heq] at hu_le
        have h1 : (u + lam ^ 2) / (2 * lam) ≤ y := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        have hnum_nn : 0 ≤ (u + lam ^ 2) / (2 * lam) := by positivity
        nlinarith
    exact ⟨haK_sq, by linarith⟩
  · intro Ω _ dist V_P A_K u lam hAK hlam hu hVP hEV m hm0
    have hconv := (clippedQuadGain_mono_convex_and_sqrt_concave hlam.le).2.1
    have hmono := (clippedQuadGain_mono_convex_and_sqrt_concave hlam.le).1
    have hx_mem : ∀ ω ∈ (Finset.univ : Finset Ω), m * V_P ω ∈ Set.Ici (0 : ℝ) :=
      fun ω _ => mul_nonneg hm0 (hVP ω)
    have hjen := jensen_finset hconv Finset.univ dist.prob (fun ω => m * V_P ω)
      (fun ω _ => dist.nonneg ω) dist.sum_one hx_mem
    have hmean : ∑ ω : Ω, dist.prob ω * (m * V_P ω) = m * ∑ ω, dist.prob ω * V_P ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ω _ => by ring)
    rw [hmean] at hjen
    have hsqrt_pos : 0 < Real.sqrt A_K := Real.sqrt_pos.mpr hAK
    have hm_prod_ge : sc7aAK A_K u lam * Real.sqrt A_K ≤ m * ∑ ω, dist.prob ω * V_P ω := by
      dsimp [m]
      have h1 : (6 * sc7aAK A_K u lam) * ((1 / 6 : ℝ) * Real.sqrt A_K) = sc7aAK A_K u lam * Real.sqrt A_K := by
        ring
      have haK_nn : 0 ≤ sc7aAK A_K u lam := by
        unfold sc7aAK
        split_ifs
        · exact div_nonneg (Real.sqrt_nonneg _) hsqrt_pos.le
        · exact div_nonneg (by positivity) hsqrt_pos.le
      have hmul := mul_le_mul_of_nonneg_left hEV (by linarith : 0 ≤ 6 * sc7aAK A_K u lam)
      linarith
    have hm_arg : sc7aAK A_K u lam * Real.sqrt A_K =
        if Real.sqrt u ≤ lam then Real.sqrt u else (u + lam ^ 2) / (2 * lam) := by
      unfold sc7aAK
      exact div_mul_cancel₀ _ hsqrt_pos.ne'
    have hgain_arg_ge_u : u ≤ clippedQuadGain lam (sc7aAK A_K u lam * Real.sqrt A_K) := by
      rw [hm_arg]
      split_ifs with hle
      · unfold clippedQuadGain
        rw [abs_of_nonneg (Real.sqrt_nonneg _), max_eq_left (sub_nonpos.mpr hle),
          zero_pow (by norm_num), sub_zero, Real.sq_sqrt hu]
      · have hlt : lam < Real.sqrt u := lt_of_not_ge hle
        have hlam_sq : lam ^ 2 < u := by
          have : lam ^ 2 < (Real.sqrt u) ^ 2 := by nlinarith
          rwa [Real.sq_sqrt hu] at this
        have hge_lam : lam ≤ (u + lam ^ 2) / (2 * lam) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith
        unfold clippedQuadGain
        rw [abs_of_nonneg (le_trans hlam.le hge_lam), max_eq_right (sub_nonneg.mpr hge_lam)]
        have hid : ((u + lam ^ 2) / (2 * lam)) ^ 2 - ((u + lam ^ 2) / (2 * lam) - lam) ^ 2 = u := by
          field_simp [hlam.ne']
          ring
        linarith
    have harg_nn : 0 ≤ sc7aAK A_K u lam * Real.sqrt A_K := by
      rw [hm_arg]
      split_ifs
      · exact Real.sqrt_nonneg _
      · positivity
    exact le_trans hgain_arg_ge_u (le_trans (hmono _ _ harg_nn hm_prod_ge) hjen)

/-- Weighted Cauchy-Schwarz on a finite probability space:
`(∑ ω, p ω * (x ω * y ω)) ^ 2 ≤ (∑ ω, p ω * (x ω) ^ 2) * (∑ ω, p ω * (y ω) ^ 2)`. -/
lemma finDist_cauchy_schwarz {Ω : Type*} [Fintype Ω] (dist : FinDist Ω)
    (x y : Ω → ℝ) :
    (∑ ω, dist.prob ω * (x ω * y ω)) ^ 2 ≤
      (∑ ω, dist.prob ω * (x ω) ^ 2) * (∑ ω, dist.prob ω * (y ω) ^ 2) := by
  set a : ℝ := ∑ ω, dist.prob ω * (x ω) ^ 2
  set b : ℝ := ∑ ω, dist.prob ω * (x ω * y ω)
  set c : ℝ := ∑ ω, dist.prob ω * (y ω) ^ 2
  have hc_nn : 0 ≤ c := Finset.sum_nonneg (fun ω _ => mul_nonneg (dist.nonneg ω) (sq_nonneg _))
  have hquad : ∀ t : ℝ, 0 ≤ a - 2 * b * t + c * t ^ 2 := by
    intro t
    have hsum : 0 ≤ ∑ ω : Ω, dist.prob ω * (x ω - t * y ω) ^ 2 :=
      Finset.sum_nonneg (fun ω _ => mul_nonneg (dist.nonneg ω) (sq_nonneg _))
    have hexp : ∑ ω : Ω, dist.prob ω * (x ω - t * y ω) ^ 2 = a - 2 * b * t + c * t ^ 2 := by
      have hterm : ∀ ω : Ω, dist.prob ω * (x ω - t * y ω) ^ 2 =
          dist.prob ω * (x ω) ^ 2 + (-(2 * t)) * (dist.prob ω * (x ω * y ω)) +
            t ^ 2 * (dist.prob ω * (y ω) ^ 2) := fun ω => by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      change a + -(2 * t) * b + t ^ 2 * c = a - 2 * b * t + c * t ^ 2
      ring
    linarith
  by_cases hc0 : c = 0
  · have hq1 := hquad (-b)
    have hq2 := hquad b
    rw [hc0] at hq1 hq2
    by_cases hb0 : b = 0
    · rw [hb0]; nlinarith
    · have ht := hquad ((a + 1) / (2 * b))
      rw [hc0] at ht
      have heq : 2 * b * ((a + 1) / (2 * b)) = a + 1 := by field_simp [hb0]
      linarith
  · have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc0)
    have ht := hquad (b / c)
    have hid : c * (a - 2 * b * (b / c) + c * (b / c) ^ 2) = a * c - b ^ 2 := by
      field_simp [hc_pos.ne']
      ring
    have hprod : 0 ≤ c * (a - 2 * b * (b / c) + c * (b / c) ^ 2) :=
      mul_nonneg hc_pos.le ht
    linarith

/-- **SC7b**: Pilot comparison inequalities `K Γ / (1 + K Γ) ≤ A_K ≤ min 1 (2 K Γ)`,
`(2 / √π) * (2 / 3) ≥ 2 / 3` via `π ≤ 4`, and `E[V_P] ≥ (1/6) √A_K` for `P = ⌈K/2⌉`. -/
theorem sc7b_ev_p_lower_sixth_sqrt_ak :
    (∀ {Ω : Type*} [Fintype Ω] (dist : FinDist Ω) (K : ℕ) (Γ A_K : ℝ) (v u : Ω → ℝ),
      0 ≤ Γ → 0 ≤ A_K →
      (∑ ω, dist.prob ω * (v ω) ^ 2 = A_K) →
      (∑ ω, dist.prob ω * (u ω) ^ 2 = 1 + (K : ℝ) * Γ) →
      (∑ ω, dist.prob ω * (v ω * u ω) = Real.sqrt ((K : ℝ) * Γ)) →
      (K : ℝ) * Γ / (1 + (K : ℝ) * Γ) ≤ A_K) ∧
    (∀ (K : ℕ) (Γ A_K V_K_sq_mean I_gU : ℝ),
      0 ≤ Γ → 0 ≤ A_K → A_K ≤ 1 →
      A_K = V_K_sq_mean →
      V_K_sq_mean / 2 ≤ I_gU →
      I_gU ≤ (K : ℝ) * Γ →
      A_K ≤ min 1 (2 * (K : ℝ) * Γ)) ∧
    ((2 / 3 : ℝ) ≤ (2 / Real.sqrt Real.pi) * (2 / 3)) ∧
    (∀ (K : ℕ) (Γ A_K E_VP : ℝ),
      1 ≤ K → 0 ≤ Γ → 0 ≤ A_K → A_K ≤ min 1 (2 * (K : ℝ) * Γ) →
      let P : ℕ := Nat.ceil ((K : ℝ) / 2)
      (1 / 3 : ℝ) * min 1 (Real.sqrt ((P : ℝ) * Γ)) ≤ E_VP →
      K ≤ 2 * P ∧ (1 / 6 : ℝ) * Real.sqrt A_K ≤ E_VP) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Ω _ dist K Γ A_K v u hΓ _hAK hv hu hvu
    have hcs := finDist_cauchy_schwarz dist v u
    rw [hv, hu, hvu, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg K) hΓ)] at hcs
    have hden_pos : 0 < 1 + (K : ℝ) * Γ := by positivity
    rw [div_le_iff₀ hden_pos]
    exact hcs
  · intro K Γ A_K V_K_sq_mean I_gU _hΓ _hAK hAK1 hV hhalf hI
    refine le_min hAK1 ?_
    linarith
  · have hpi_le : Real.sqrt Real.pi ≤ 2 := by
      have hsq : Real.sqrt Real.pi ≤ Real.sqrt 4 := Real.sqrt_le_sqrt Real.pi_le_four
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have h1 : (1 : ℝ) ≤ 2 / Real.sqrt Real.pi := by
      rw [one_le_div hpi_pos]
      exact hpi_le
    nlinarith
  · intro K Γ A_K E_VP _hK hΓ _hAK hAK_le P hE
    have hceil : (K : ℝ) / 2 ≤ (P : ℝ) := Nat.le_ceil ((K : ℝ) / 2)
    have hK2P_real : (K : ℝ) ≤ 2 * (P : ℝ) := by linarith
    have hK2P : K ≤ 2 * P := by exact_mod_cast hK2P_real
    have hAK_le_1 : A_K ≤ 1 := le_trans hAK_le (min_le_left _ _)
    have hAK_le_4PG : A_K ≤ 4 * ((P : ℝ) * Γ) := by
      have h1 : A_K ≤ 2 * (K : ℝ) * Γ := le_trans hAK_le (min_le_right _ _)
      have h2 : 2 * (K : ℝ) * Γ ≤ 4 * ((P : ℝ) * Γ) := by nlinarith
      exact le_trans h1 h2
    have hsqrt_le_1 : Real.sqrt A_K ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hAK_le_1
    have hsqrt_le_2 : Real.sqrt A_K ≤ 2 * Real.sqrt ((P : ℝ) * Γ) := by
      have h1 := Real.sqrt_le_sqrt hAK_le_4PG
      have h2 : Real.sqrt (4 * ((P : ℝ) * Γ)) = 2 * Real.sqrt ((P : ℝ) * Γ) := by
        rw [show (4 : ℝ) * ((P : ℝ) * Γ) = 2 ^ 2 * ((P : ℝ) * Γ) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      linarith
    have hmin_le : Real.sqrt A_K ≤ 2 * min 1 (Real.sqrt ((P : ℝ) * Γ)) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      exact le_min (by linarith [hsqrt_le_1]) hsqrt_le_2
    exact ⟨hK2P, by linarith⟩

/-- Auxiliary inequality: `readGainSq β m - β^2 ≤ m^2` for all `0 ≤ β < 1`, `0 ≤ m ≤ 1`. -/
lemma readGainSq_sub_sq_le_sq {β m : ℝ} (_hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (_hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    readGainSq β m - β ^ 2 ≤ m ^ 2 := by
  unfold readGainSq
  have hβ_sq : β ^ 2 < 1 := by nlinarith
  have hm_sq : m ^ 2 ≤ 1 := by nlinarith
  have hden_pos : 0 < 1 - β ^ 2 * m ^ 2 := by nlinarith [sq_nonneg β, sq_nonneg m, hβ_sq, hm_sq]
  have hnum_diff : (1 - β ^ 2) ^ 2 ≤ 1 - β ^ 2 * m ^ 2 := by
    have hid : (1 - β ^ 2 * m ^ 2) - (1 - β ^ 2) ^ 2 = β ^ 2 * (2 - β ^ 2 - m ^ 2) := by ring
    have h2 : 0 ≤ 2 - β ^ 2 - m ^ 2 := by nlinarith
    nlinarith [sq_nonneg β]
  have hmul : (1 - β ^ 2) ^ 2 * m ^ 2 ≤ (1 - β ^ 2 * m ^ 2) * m ^ 2 :=
    mul_le_mul_of_nonneg_right hnum_diff (sq_nonneg m)
  rw [add_sub_cancel_left, div_le_iff₀ hden_pos]
  nlinarith

/-- Nonnegative lower bound `0 ≤ readGainSq β m - β^2` for all `0 ≤ β < 1`, `0 ≤ m ≤ 1`. -/
lemma readGainSq_sub_sq_nonneg {β m : ℝ} (_hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (_hm0 : 0 ≤ m) (_hm1 : m ≤ 1) :
    0 ≤ readGainSq β m - β ^ 2 := by
  unfold readGainSq
  have hβ_sq : β ^ 2 < 1 := by nlinarith
  have hm_sq : m ^ 2 ≤ 1 := by nlinarith
  have hden_pos : 0 < 1 - β ^ 2 * m ^ 2 := by nlinarith [sq_nonneg β, sq_nonneg m, hβ_sq, hm_sq]
  rw [add_sub_cancel_left]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hden_pos.le

/-- **SC7**: Exact feasibility criterion `ϑ ≤ q ∧ E[h_λ(V_K)] ≥ u` (via concavity of
`y ↦ h_λ(√y)` for the converse and adaptive `6 a_K` shell vs full-information 3-word coding `≤ 3 log 2`
for sufficiency). -/
theorem sc7_full_feasible_range :
    (∀ {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
      (dist1 : FinDist Ω₁) (dist2 : FinDist Ω₂)
      (bf : Ω₁ → ℝ) (V : Ω₂ → ℝ) (lam u : ℝ),
      0 ≤ lam → (∀ ω₁, 0 ≤ bf ω₁) → (∀ ω₂, 0 ≤ V ω₂) →
      u ≤ ∑ ω₁, ∑ ω₂, dist1.prob ω₁ * dist2.prob ω₂ * clippedQuadGain lam (bf ω₁ * V ω₂) →
      let A_K : ℝ := ∑ ω₂, dist2.prob ω₂ * (V ω₂) ^ 2
      let E_bf2 : ℝ := ∑ ω₁, dist1.prob ω₁ * (bf ω₁) ^ 2
      u ≤ clippedQuadGain lam (Real.sqrt (A_K * E_bf2))) ∧
    (∀ {Ω : Type*} [Fintype Ω] (dist : FinDist Ω)
      (V_P : Ω → ℝ) (A_K u lam : ℝ),
      0 < A_K → 0 < lam → 0 ≤ u →
      (∀ ω, V_P ω ∈ Set.Icc (0 : ℝ) 1) →
      (1 / 6 : ℝ) * Real.sqrt A_K ≤ ∑ ω, dist.prob ω * V_P ω →
      u ≤ ∑ ω, dist.prob ω * clippedQuadGain lam (1 * V_P ω) →
      let a_K : ℝ := sc7aAK A_K u lam
      ∃ m_cal r_ov : ℝ,
        0 ≤ m_cal ∧ m_cal ≤ 1 ∧
        u ≤ ∑ ω, dist.prob ω * clippedQuadGain lam (m_cal * V_P ω) ∧
        r_ov = (if 6 * a_K ≤ 4 / 5 then phiCap m_cal else 3 * Real.log 2) ∧
        r_ov ≤ 3 * Real.log 2 ∧ r_ov ≤ 150 * a_K ^ 2) := by
  refine ⟨?_, ?_⟩
  · intro Ω₁ Ω₂ _ _ dist1 dist2 bf V lam u hlam hbf hV hu
    dsimp only
    set A_K : ℝ := ∑ ω₂, dist2.prob ω₂ * (V ω₂) ^ 2
    set E_bf2 : ℝ := ∑ ω₁, dist1.prob ω₁ * (bf ω₁) ^ 2
    have hconc := (clippedQuadGain_mono_convex_and_sqrt_concave hlam).2.2.2
    let S : Finset (Ω₁ × Ω₂) := Finset.univ
    let w : Ω₁ × Ω₂ → ℝ := fun p => dist1.prob p.1 * dist2.prob p.2
    let y : Ω₁ × Ω₂ → ℝ := fun p => (bf p.1 * V p.2) ^ 2
    have hw_nn : ∀ p ∈ S, 0 ≤ w p := fun p _ => mul_nonneg (dist1.nonneg p.1) (dist2.nonneg p.2)
    have hw_sum : ∑ p ∈ S, w p = 1 := by
      dsimp [S, w]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, dist2.sum_one, mul_one, dist1.sum_one]
    have hy_mem : ∀ p ∈ S, y p ∈ Set.Ici (0 : ℝ) := fun p _ => sq_nonneg _
    have hjen := jensen_finset_concave hconc S w y hw_nn hw_sum hy_mem
    have hy_eq : ∀ p : Ω₁ × Ω₂,
        clippedQuadGain lam (Real.sqrt (y p)) = clippedQuadGain lam (bf p.1 * V p.2) := by
      intro p
      dsimp [y]
      rw [Real.sqrt_sq (mul_nonneg (hbf p.1) (hV p.2))]
    have hlhs_eq : ∑ p ∈ S, w p * clippedQuadGain lam (Real.sqrt (y p)) =
        ∑ ω₁, ∑ ω₂, dist1.prob ω₁ * dist2.prob ω₂ * clippedQuadGain lam (bf ω₁ * V ω₂) := by
      dsimp [S, w]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun ω₁ _ => Finset.sum_congr rfl (fun ω₂ _ => ?_))
      rw [hy_eq ⟨ω₁, ω₂⟩, mul_assoc]
    have hmean_eq : ∑ p ∈ S, w p * y p = A_K * E_bf2 := by
      dsimp [S, w, y, A_K, E_bf2]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ ω₁ ω₂,
          dist1.prob ω₁ * dist2.prob ω₂ * (bf ω₁ * V ω₂) ^ 2 =
            (dist1.prob ω₁ * (bf ω₁) ^ 2) * (dist2.prob ω₂ * (V ω₂) ^ 2) := fun ω₁ ω₂ => by ring
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [hlhs_eq, hmean_eq] at hjen
    exact le_trans hu hjen
  · intro Ω _ dist V_P A_K u lam hAK hlam hu0 hVP hEP_ge hu_full a_K
    have haK_nn : 0 ≤ a_K := by
      dsimp [a_K, sc7aAK]
      refine div_nonneg ?_ (Real.sqrt_nonneg _)
      split_ifs
      · exact Real.sqrt_nonneg _
      · exact div_nonneg (add_nonneg hu0 (sq_nonneg _)) (by linarith only [hlam])
    have hlog2 := log_two_tight_bounds
    by_cases hsmall : 6 * a_K ≤ 4 / 5
    · refine ⟨6 * a_K, phiCap (6 * a_K), by linarith only [haK_nn], by linarith only [hsmall], ?_, ?_, ?_, ?_⟩
      · exact sc7a_weak_frame_short_radius_order.2 dist V_P A_K u lam hAK hlam hu0
          (fun ω => (hVP ω).1) hEP_ge (by linarith only [haK_nn])
      · split_ifs; rfl
      · have hphi := (phiCap_and_deriv_bounds (v := 6 * a_K)
          (by linarith only [haK_nn]) (by linarith only [hsmall])).2.2.2
        have hsq_ub : (6 * a_K) ^ 2 ≤ 16 / 25 := by
          have h1 : (6 * a_K) ^ 2 ≤ (4 / 5 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by linarith only [haK_nn]) hsmall 2
          linarith only [h1, (by norm_num : (4 / 5 : ℝ) ^ 2 = 16 / 25)]
        have hden_lo : (18 / 25 : ℝ) ≤ 2 * (1 - (6 * a_K) ^ 2) := by linarith only [hsq_ub]
        have hdiv_ub : (6 * a_K) ^ 2 / (2 * (1 - (6 * a_K) ^ 2)) ≤ (16 / 25 : ℝ) / (18 / 25) :=
          div_le_div₀ (by positivity) hsq_ub (by norm_num) hden_lo
        have h89 : (16 / 25 : ℝ) / (18 / 25) = 8 / 9 := by norm_num
        linarith only [hphi, hdiv_ub, h89, hlog2.1]
      · have hphi := (phiCap_and_deriv_bounds (v := 6 * a_K)
          (by linarith only [haK_nn]) (by linarith only [hsmall])).2.2.2
        have hsq_ub : (6 * a_K) ^ 2 ≤ 16 / 25 := by
          have h1 : (6 * a_K) ^ 2 ≤ (4 / 5 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by linarith only [haK_nn]) hsmall 2
          linarith only [h1, (by norm_num : (4 / 5 : ℝ) ^ 2 = 16 / 25)]
        have hden_lo : (18 / 25 : ℝ) ≤ 2 * (1 - (6 * a_K) ^ 2) := by linarith only [hsq_ub]
        have hdiv_ub : (6 * a_K) ^ 2 / (2 * (1 - (6 * a_K) ^ 2)) ≤ (6 * a_K) ^ 2 / (18 / 25) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hden_lo
        have hid : (6 * a_K) ^ 2 / (18 / 25 : ℝ) = 50 * a_K ^ 2 := by ring
        linarith only [hphi, hdiv_ub, hid, sq_nonneg a_K]
    · have haK_gt : 2 / 15 < a_K := by
        have hgt : 4 / 5 < 6 * a_K := lt_of_not_ge hsmall
        linarith only [hgt]
      refine ⟨1, 3 * Real.log 2, zero_le_one, le_rfl, hu_full, ?_, le_rfl, ?_⟩
      · split_ifs; rfl
      · have hsq_gt : (2 / 15 : ℝ) ^ 2 ≤ a_K ^ 2 :=
          pow_le_pow_left₀ (by norm_num) haK_gt.le 2
        have h150 : (8 / 3 : ℝ) ≤ 150 * a_K ^ 2 := by linarith only [hsq_gt]
        linarith only [hlog2.2, h150]

/-- **FI2a**: Global `1/32` non-completion variance charge outside the nominal sound menu,
valid in both `(3/5, 2/5)` and vanishing-`β` contact regimes (`1/20 < χ < 1/5`, `β ≤ α`). -/
theorem fi2a_noncompletion_variance_charge
    (β t z x u R_c χ α : ℝ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (_ht0 : 0 < t) (_htβ : t < β)
    (hzβ : β < z) (hz_ub : z ≤ 4 * β / 3) (hz1 : z < 1)
    (_hχ_lo : 1 / 20 < χ) (hχ_hi : χ < 1 / 5) (_hαβ : β ≤ α)
    (hgap : (2 / 15 : ℝ) * β ^ 2 ≤ α * (β - t) - χ * β ^ 2)
    (hRc_stop : phiCap z - α * (z - x) - χ * (z ^ 2 - u) = R_c)
    (hGrad : α + 2 * z * χ = phiCapDeriv z)
    (hRead0 : R_c + α * (t - x) + χ * (β ^ 2 - u) = 0) :
    ∀ (A : Bool) (m : ℝ), m ∈ Set.Icc (0 : ℝ) 1 →
      let a' : ℝ := if A = false then m else t + max 0 (m - β)
      let g' : ℝ := if A = false then m ^ 2 else readGainSq β m
      (1 / 32 : ℝ) * (m - if A = false then z else 0) ^ 2 ≤
        phiCap m - R_c - α * (a' - x) - χ * (g' - u) := by
  intro A m hm
  have hm0 : 0 ≤ m := hm.1
  have hm1 : m ≤ 1 := hm.2
  have hz0 : 0 ≤ z := by linarith
  have hstop_slack :
      ((1 - 2 * χ) / 2) * (m - z) ^ 2 ≤ phiCap m - R_c - α * (m - x) - χ * (m ^ 2 - u) := by
    have hq := phiCap_quadratic_lower (by linarith : -1 < z) hz1 (by linarith [hm0]) hm1
    have hid : phiCap z + phiCapDeriv z * (m - z) + (1 / 2 : ℝ) * (m - z) ^ 2 =
        R_c + α * (m - x) + χ * (m ^ 2 - u) + ((1 - 2 * χ) / 2) * (m - z) ^ 2 := by
      have hr : R_c = phiCap z - α * (z - x) - χ * (z ^ 2 - u) := hRc_stop.symm
      have hg : phiCapDeriv z = α + 2 * z * χ := hGrad.symm
      rw [hr, hg]
      ring
    linarith
  cases A
  · change (1 / 32 : ℝ) * (m - z) ^ 2 ≤ phiCap m - R_c - α * (m - x) - χ * (m ^ 2 - u)
    have hcoef : (1 / 32 : ℝ) ≤ (1 - 2 * χ) / 2 := by linarith
    have hsq : (1 / 32 : ℝ) * (m - z) ^ 2 ≤ ((1 - 2 * χ) / 2) * (m - z) ^ 2 :=
      mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    linarith
  · change (1 / 32 : ℝ) * (m - 0) ^ 2 ≤
        phiCap m - R_c - α * (t + max 0 (m - β) - x) - χ * (readGainSq β m - u)
    rw [sub_zero]
    have hgain_le : readGainSq β m - β ^ 2 ≤ m ^ 2 :=
      readGainSq_sub_sq_le_sq hβ0.le hβ1 hm0 hm1
    have hχ_pos : 0 < χ := by linarith
    by_cases hmβ : m ≤ β
    · have hmax : max 0 (m - β) = 0 := max_eq_left (sub_nonpos.mpr hmβ)
      rw [hmax, add_zero]
      have hphi : m ^ 2 / 2 ≤ phiCap m := phiCap_ge_sq_div_two (by linarith) hm1
      have hid : R_c + α * (t - x) + χ * (readGainSq β m - u) =
          (R_c + α * (t - x) + χ * (β ^ 2 - u)) + χ * (readGainSq β m - β ^ 2) := by ring
      have h_val : phiCap m - R_c - α * (t - x) - χ * (readGainSq β m - u) =
          phiCap m - (R_c + α * (t - x) + χ * (readGainSq β m - u)) := by ring
      rw [h_val, hid, hRead0, zero_add]
      have hχm : χ * (readGainSq β m - β ^ 2) ≤ χ * m ^ 2 :=
        mul_le_mul_of_nonneg_left hgain_le hχ_pos.le
      nlinarith [sq_nonneg m]
    · have hm_gt : β < m := lt_of_not_ge hmβ
      have hmax : max 0 (m - β) = m - β := max_eq_right (sub_nonneg.mpr hm_gt.le)
      rw [hmax]
      have hid : phiCap m - R_c - α * (t + (m - β) - x) - χ * (readGainSq β m - u) =
          (phiCap m - R_c - α * (m - x) - χ * (m ^ 2 - u)) +
            (α * (β - t) + χ * (m ^ 2 - readGainSq β m)) := by ring
      have hdiff_g : -β ^ 2 ≤ m ^ 2 - readGainSq β m := by linarith
      have hextra : (2 / 15 : ℝ) * β ^ 2 ≤ α * (β - t) + χ * (m ^ 2 - readGainSq β m) := by
        have h1 : χ * (-β ^ 2) ≤ χ * (m ^ 2 - readGainSq β m) :=
          mul_le_mul_of_nonneg_left hdiff_g hχ_pos.le
        linarith
      have hstop30 : (3 / 10 : ℝ) * (m - z) ^ 2 ≤ phiCap m - R_c - α * (m - x) - χ * (m ^ 2 - u) := by
        have h1 : (3 / 10 : ℝ) ≤ (1 - 2 * χ) / 2 := by linarith
        exact le_trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) hstop_slack
      have hm_sq_le : m ^ 2 ≤ 2 * (m - z) ^ 2 + 2 * z ^ 2 := by
        have hdiff_sq : 0 ≤ (m - 2 * z) ^ 2 := sq_nonneg _
        linarith
      have hz_sq_le : z ^ 2 / 16 ≤ (2 / 15 : ℝ) * β ^ 2 := by
        have h1 : z ^ 2 ≤ (16 / 9 : ℝ) * β ^ 2 := by nlinarith [hz0, hz_ub]
        have h2 : z ^ 2 / 16 ≤ β ^ 2 / 9 := by linarith [h1]
        linarith [h2, sq_nonneg β]
      have hcomb : (1 / 32 : ℝ) * m ^ 2 ≤ (3 / 10 : ℝ) * (m - z) ^ 2 + (2 / 15 : ℝ) * β ^ 2 := by
        have h1 : (1 / 32 : ℝ) * m ^ 2 ≤ (1 / 16 : ℝ) * (m - z) ^ 2 + z ^ 2 / 16 := by linarith
        have h2 : (1 / 16 : ℝ) * (m - z) ^ 2 ≤ (3 / 10 : ℝ) * (m - z) ^ 2 :=
          mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
        linarith
      linarith

/-- **FI2**: Auxiliary posterior charge `J_* = E[Φ(m)]` in the hidden-panel model:
`(1) r ≥ J_* + r_pair / c_s` from `H(M | O, R) ≥ n J_*`;
`(2) r ≥ J_* + r_pair + L_+ / (2n)` with pre-sampled cell simulation;
`(3) (a_K^2 - z^2)/2 ≤ s` from independent full-panel + `K`-pilot Jensen bound. -/
theorem fi2_hidden_panel_charge
    (r J_star r_pair c_s n L_plus : ℝ)
    (hcs_pos : 0 < c_s) (hn_pos : 0 < n) (hL_nn : 0 ≤ L_plus)
    (hchain1 : c_s * J_star + r_pair ≤ c_s * r)
    (hchain2 : J_star + r_pair + L_plus / (2 * n) ≤ r) :
    J_star + r_pair / c_s ≤ r ∧
    J_star + r_pair + L_plus / (2 * n) ≤ r ∧
    (∀ (R_c β z a_K : ℝ) {Ω : Type*} [Fintype Ω] (dist : FinDist Ω)
      (m : Ω → ℝ) (V_K : Ω → ℝ),
      0 ≤ β → β < 1 → 0 ≤ z → z < 1 → 0 ≤ a_K →
      (∀ ω, m ω ∈ Set.Icc (0 : ℝ) 1) →
      (2 * R_c ≤ z ^ 2 - β ^ 2) →
      (∑ ω, dist.prob ω * phiCap (m ω) ≤ J_star) →
      (a_K ≤ ∑ ω, dist.prob ω * (Real.sqrt (readGainSq β (m ω)) * V_K ω)) →
      (∑ ω, dist.prob ω * (readGainSq β (m ω) * (V_K ω) ^ 2) ≤
        ∑ ω, dist.prob ω * readGainSq β (m ω)) →
      (a_K ^ 2 - z ^ 2) / 2 ≤ r - r_pair - R_c) := by
  refine ⟨?_, hchain2, ?_⟩
  · rw [← mul_le_mul_iff_right₀ hcs_pos]
    have hlhs : (J_star + r_pair / c_s) * c_s = c_s * J_star + r_pair := by
      field_simp [hcs_pos.ne']
    linarith
  · intro R_c β z a_K Ω _ dist m V_K hβ0 hβ1 _hz0 _hz1 haK hm hRc hJ_avg haK_le hind
    have hphi_sq : (∑ ω, dist.prob ω * (m ω) ^ 2) / 2 ≤ ∑ ω, dist.prob ω * phiCap (m ω) := by
      have hterm : ∀ ω : Ω, dist.prob ω * ((m ω) ^ 2 / 2) ≤ dist.prob ω * phiCap (m ω) := by
        intro ω
        exact mul_le_mul_of_nonneg_left
          (phiCap_ge_sq_div_two (by linarith [(hm ω).1]) (hm ω).2) (dist.nonneg ω)
      have hs := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hterm ω)
      have hpt : ∀ ω : Ω, dist.prob ω * ((m ω) ^ 2 / 2) = (dist.prob ω * (m ω) ^ 2) * (2 : ℝ)⁻¹ :=
        fun ω => by ring
      have hl : (∑ ω : Ω, dist.prob ω * (m ω) ^ 2) / 2 =
          ∑ ω : Ω, dist.prob ω * ((m ω) ^ 2 / 2) := by
        simp_rw [hpt, ← Finset.sum_mul, ← div_eq_mul_inv]
      linarith
    have hread_avg : ∑ ω, dist.prob ω * readGainSq β (m ω) ≤ β ^ 2 + 2 * J_star := by
      have hpt : ∀ ω : Ω, dist.prob ω * readGainSq β (m ω) ≤
          dist.prob ω * (β ^ 2 + (m ω) ^ 2) := by
        intro ω
        have hg := readGainSq_sub_sq_le_sq hβ0 hβ1 (hm ω).1 (hm ω).2
        exact mul_le_mul_of_nonneg_left (by linarith) (dist.nonneg ω)
      have hs := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hpt ω)
      have hr : ∑ ω : Ω, dist.prob ω * (β ^ 2 + (m ω) ^ 2) =
          β ^ 2 * (∑ ω, dist.prob ω) + ∑ ω, dist.prob ω * (m ω) ^ 2 := by
        have h1 : ∀ ω : Ω, dist.prob ω * (β ^ 2 + (m ω) ^ 2) =
            β ^ 2 * dist.prob ω + dist.prob ω * (m ω) ^ 2 := fun ω => by ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hr, dist.sum_one, mul_one] at hs
      linarith
    have hcs := finDist_cauchy_schwarz dist
      (fun ω => Real.sqrt (readGainSq β (m ω)) * V_K ω) (fun _ => 1)
    have hnorm : ∀ ω, (Real.sqrt (readGainSq β (m ω)) * V_K ω) ^ 2 =
        readGainSq β (m ω) * (V_K ω) ^ 2 := by
      intro ω
      have hg_nn : 0 ≤ readGainSq β (m ω) := by
        have h0 := readGainSq_sub_sq_nonneg hβ0 hβ1 (hm ω).1 (hm ω).2
        linarith [sq_nonneg β]
      rw [mul_pow, Real.sq_sqrt hg_nn]
    simp_rw [hnorm, mul_one, one_pow, mul_one] at hcs
    rw [dist.sum_one, mul_one] at hcs
    have haK_sq_le : a_K ^ 2 ≤ β ^ 2 + 2 * J_star := by
      have hsq : a_K ^ 2 ≤ (∑ ω, dist.prob ω * (Real.sqrt (readGainSq β (m ω)) * V_K ω)) ^ 2 :=
        pow_le_pow_left₀ haK haK_le 2
      exact le_trans hsq (le_trans hcs (le_trans hind hread_avg))
    have hL_term : 0 ≤ L_plus / (2 * n) := div_nonneg hL_nn (by linarith)
    linarith

/-- **FI2b**: Enlarged-history charge inequality combining `FI2` and `FI2a`:
`E_2/32 + α a_+ + χ g_+ + L_+/(2n) ≤ s` and explicit `g_+ ≤ 20 s` bound. -/
theorem fi2b_enlarged_sign_bias_20s
    {Ω : Type*} [Fintype Ω] (dist : FinDist Ω)
    (A : Ω → Bool) (m : Ω → ℝ) (hm : ∀ ω, m ω ∈ Set.Icc (0 : ℝ) 1)
    (β t z x u R_c χ α r r_pair n L_plus : ℝ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (ht0 : 0 < t) (htβ : t < β)
    (hzβ : β < z) (hz_ub : z ≤ 4 * β / 3) (hz1 : z < 1)
    (hχ_lo : 1 / 20 < χ) (hχ_hi : χ < 1 / 5) (hαβ : β ≤ α)
    (hgap : (2 / 15 : ℝ) * β ^ 2 ≤ α * (β - t) - χ * β ^ 2)
    (hRc_stop : phiCap z - α * (z - x) - χ * (z ^ 2 - u) = R_c)
    (hGrad : α + 2 * z * χ = phiCapDeriv z)
    (hRead0 : R_c + α * (t - x) + χ * (β ^ 2 - u) = 0)
    (hn_pos : 0 < n) (hL_nn : 0 ≤ L_plus)
    (hr : ∑ ω, dist.prob ω * phiCap (m ω) + L_plus / (2 * n) ≤ r - r_pair)
    (ha_nn : 0 ≤ (∑ ω, dist.prob ω * (if A ω = false then m ω else t + max 0 (m ω - β))) - x)
    (hg_nn : 0 ≤ (∑ ω, dist.prob ω * (if A ω = false then (m ω) ^ 2 else readGainSq β (m ω))) - u) :
    let E_2 : ℝ := ∑ ω, dist.prob ω * (m ω - if A ω = false then z else 0) ^ 2
    let a_plus : ℝ := (∑ ω, dist.prob ω * (if A ω = false then m ω else t + max 0 (m ω - β))) - x
    let g_plus : ℝ := (∑ ω, dist.prob ω * (if A ω = false then (m ω) ^ 2 else readGainSq β (m ω))) - u
    let s : ℝ := r - r_pair - R_c
    E_2 / 32 + α * a_plus + χ * g_plus + L_plus / (2 * n) ≤ s ∧
    0 ≤ E_2 ∧ E_2 ≤ 32 * s ∧ α * a_plus ≤ s ∧ χ * g_plus ≤ s ∧ g_plus ≤ 20 * s := by
  intro E_2 a_plus g_plus s
  have hpt : ∀ ω : Ω,
      dist.prob ω * ((1 / 32 : ℝ) * (m ω - if A ω = false then z else 0) ^ 2) ≤
        dist.prob ω * (phiCap (m ω) - R_c -
          α * ((if A ω = false then m ω else t + max 0 (m ω - β)) - x) -
          χ * ((if A ω = false then (m ω) ^ 2 else readGainSq β (m ω)) - u)) := by
    intro ω
    have hfi2a := fi2a_noncompletion_variance_charge β t z x u R_c χ α
      hβ0 hβ1 ht0 htβ hzβ hz_ub hz1 hχ_lo hχ_hi hαβ hgap hRc_stop hGrad hRead0 (A ω) (m ω) (hm ω)
    exact mul_le_mul_of_nonneg_left hfi2a (dist.nonneg ω)
  have hsum := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hpt ω)
  have hlhs : ∑ ω : Ω, dist.prob ω * ((1 / 32 : ℝ) * (m ω - if A ω = false then z else 0) ^ 2) =
      E_2 / 32 := by
    dsimp [E_2]
    have hpt : ∀ ω : Ω, dist.prob ω * ((1 / 32 : ℝ) * (m ω - if A ω = false then z else 0) ^ 2) =
        (dist.prob ω * (m ω - if A ω = false then z else 0) ^ 2) * (32 : ℝ)⁻¹ := fun ω => by ring
    simp_rw [hpt, ← Finset.sum_mul, ← div_eq_mul_inv]
  have hrhs : ∑ ω : Ω, dist.prob ω * (phiCap (m ω) - R_c -
        α * ((if A ω = false then m ω else t + max 0 (m ω - β)) - x) -
        χ * ((if A ω = false then (m ω) ^ 2 else readGainSq β (m ω)) - u)) =
      (∑ ω, dist.prob ω * phiCap (m ω)) - R_c - α * a_plus - χ * g_plus := by
    dsimp [a_plus, g_plus]
    have hsplit : ∀ ω : Ω, dist.prob ω * (phiCap (m ω) - R_c -
          α * ((if A ω = false then m ω else t + max 0 (m ω - β)) - x) -
          χ * ((if A ω = false then (m ω) ^ 2 else readGainSq β (m ω)) - u)) =
        dist.prob ω * phiCap (m ω) - R_c * dist.prob ω -
          α * (dist.prob ω * (if A ω = false then m ω else t + max 0 (m ω - β)) - x * dist.prob ω) -
          χ * (dist.prob ω * (if A ω = false then (m ω) ^ 2 else readGainSq β (m ω)) - u * dist.prob ω) :=
      fun ω => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, dist.sum_one, mul_one]
  have hmain : E_2 / 32 + α * a_plus + χ * g_plus + L_plus / (2 * n) ≤ s := by
    dsimp [s]
    linarith
  have hE2_nn : 0 ≤ E_2 := Finset.sum_nonneg (fun ω _ => mul_nonneg (dist.nonneg ω) (sq_nonneg _))
  have hα_nn : 0 ≤ α := by linarith
  have hχ_nn : 0 ≤ χ := by linarith
  have hL_term : 0 ≤ L_plus / (2 * n) := div_nonneg hL_nn (by linarith)
  have hαa_nn : 0 ≤ α * a_plus := mul_nonneg hα_nn ha_nn
  have hχg_nn : 0 ≤ χ * g_plus := mul_nonneg hχ_nn hg_nn
  have hχg_le : χ * g_plus ≤ s := by linarith
  have hg_20 : g_plus ≤ 20 * s := by
    have h1 : (1 / 20 : ℝ) * g_plus ≤ χ * g_plus := mul_le_mul_of_nonneg_right hχ_lo.le hg_nn
    linarith
  exact ⟨hmain, hE2_nn, by linarith, by linarith, hχg_le, hg_20⟩

/-- **FI2c**: Exact panel-service identity and near-uniqueness bounds `|v - w| ≤ 42 s / β^2`
and `E[m] ≤ z v + √(32 s)`, independent of the pilot record structure. -/
theorem fi2c_completion_reliability_cut
    {Ω : Type*} [Fintype Ω] (dist : FinDist Ω)
    (A : Ω → Bool) (m : Ω → ℝ) (hm : ∀ ω, m ω ∈ Set.Icc (0 : ℝ) 1)
    (β t z w x u χ α E_2 a_plus g_plus s : ℝ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (ht0 : 0 ≤ t) (ht2z : 2 * t ≤ z) (hz_ub : z ≤ 4 * β / 3)
    (hχ_lo : 1 / 20 < χ) (hαβ : β ≤ α)
    (hx_eq : x = t + w * (z - t)) (hu_eq : u = β ^ 2 + w * (z ^ 2 - β ^ 2))
    (ha_nn : 0 ≤ a_plus) (hg_nn : 0 ≤ g_plus)
    (hE2_def : E_2 = ∑ ω, dist.prob ω * (m ω - if A ω = false then z else 0) ^ 2)
    (ha_def : a_plus = (∑ ω, dist.prob ω * (if A ω = false then m ω else t + max 0 (m ω - β))) - x)
    (hg_def : g_plus = (∑ ω, dist.prob ω * (if A ω = false then (m ω) ^ 2 else readGainSq β (m ω))) - u)
    (hs_bound : E_2 / 32 + α * a_plus + χ * g_plus ≤ s) :
    let v : ℝ := ∑ ω : Ω with A ω = false, dist.prob ω
    let D_z : ℝ := (z - t) ^ 2 + β ^ 2 - t ^ 2
    β ^ 2 ≤ D_z ∧
    D_z * (v - w) = 2 * z * a_plus - g_plus +
      (∑ ω, dist.prob ω * (if A ω = false then (m ω - z) ^ 2 else readGainSq β (m ω) - β ^ 2)) -
      2 * z * (∑ ω, dist.prob ω * (if A ω = false then 0 else max 0 (m ω - β))) ∧
    |v - w| ≤ 42 * s / β ^ 2 ∧
    ∑ ω, dist.prob ω * m ω ≤ z * v + Real.sqrt (32 * s) := by
  intro v D_z
  have hz0 : 0 ≤ z := by linarith
  have hDz : β ^ 2 ≤ D_z := by
    dsimp [D_z]
    have hid : (z - t) ^ 2 + β ^ 2 - t ^ 2 = β ^ 2 + z * (z - 2 * t) := by ring
    rw [hid]
    have hmul : 0 ≤ z * (z - 2 * t) := mul_nonneg hz0 (by linarith)
    linarith
  have hDz_pos : 0 < D_z := lt_of_lt_of_le (sq_pos_of_pos hβ0) hDz
  have hid_eq : D_z * (v - w) = 2 * z * a_plus - g_plus +
      (∑ ω, dist.prob ω * (if A ω = false then (m ω - z) ^ 2 else readGainSq β (m ω) - β ^ 2)) -
      2 * z * (∑ ω, dist.prob ω * (if A ω = false then 0 else max 0 (m ω - β))) := by
    have hpt : ∀ ω : Ω,
        2 * z * (dist.prob ω * (if A ω = false then m ω else t + max 0 (m ω - β))) -
          dist.prob ω * (if A ω = false then (m ω) ^ 2 else readGainSq β (m ω)) +
          dist.prob ω * (if A ω = false then (m ω - z) ^ 2 else readGainSq β (m ω) - β ^ 2) -
          2 * z * (dist.prob ω * (if A ω = false then 0 else max 0 (m ω - β))) =
        (if A ω = false then dist.prob ω * z ^ 2 else dist.prob ω * (2 * z * t - β ^ 2)) := by
      intro ω
      cases A ω <;> simp <;> ring
    have hsum_part :
        ∑ ω : Ω, (2 * z * (dist.prob ω * (if A ω = false then m ω else t + max 0 (m ω - β))) -
          dist.prob ω * (if A ω = false then (m ω) ^ 2 else readGainSq β (m ω)) +
          dist.prob ω * (if A ω = false then (m ω - z) ^ 2 else readGainSq β (m ω) - β ^ 2) -
          2 * z * (dist.prob ω * (if A ω = false then 0 else max 0 (m ω - β)))) =
        v * z ^ 2 + (1 - v) * (2 * z * t - β ^ 2) := by
      simp_rw [hpt]
      have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Ω)
        (fun ω => A ω = false) (fun ω => dist.prob ω)).symm
      have h1v : ∑ ω : Ω with ¬(A ω = false), dist.prob ω = 1 - v := by
        linarith [hsp, dist.sum_one]
      have hs := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Ω)
        (fun ω => A ω = false)
        (fun ω => if A ω = false then dist.prob ω * z ^ 2 else dist.prob ω * (2 * z * t - β ^ 2))).symm
      have hf : ∑ ω : Ω with A ω = false,
          (if A ω = false then dist.prob ω * z ^ 2 else dist.prob ω * (2 * z * t - β ^ 2)) =
          v * z ^ 2 := by
        have hcongr : ∑ ω : Ω with A ω = false,
            (if A ω = false then dist.prob ω * z ^ 2 else dist.prob ω * (2 * z * t - β ^ 2)) =
            ∑ ω : Ω with A ω = false, dist.prob ω * z ^ 2 := by
          refine Finset.sum_congr rfl (fun ω hω => ?_)
          simp [(Finset.mem_filter.mp hω).2]
        rw [hcongr, ← Finset.sum_mul]
      have hn : ∑ ω : Ω with ¬(A ω = false),
          (if A ω = false then dist.prob ω * z ^ 2 else dist.prob ω * (2 * z * t - β ^ 2)) =
          (1 - v) * (2 * z * t - β ^ 2) := by
        have hcongr : ∑ ω : Ω with ¬(A ω = false),
            (if A ω = false then dist.prob ω * z ^ 2 else dist.prob ω * (2 * z * t - β ^ 2)) =
            ∑ ω : Ω with ¬(A ω = false), dist.prob ω * (2 * z * t - β ^ 2) := by
          refine Finset.sum_congr rfl (fun ω hω => ?_)
          simp [(Finset.mem_filter.mp hω).2]
        rw [hcongr, ← Finset.sum_mul, h1v]
      linarith
    have hsum_split :
        ∑ ω : Ω, (2 * z * (dist.prob ω * (if A ω = false then m ω else t + max 0 (m ω - β))) -
          dist.prob ω * (if A ω = false then (m ω) ^ 2 else readGainSq β (m ω)) +
          dist.prob ω * (if A ω = false then (m ω - z) ^ 2 else readGainSq β (m ω) - β ^ 2) -
          2 * z * (dist.prob ω * (if A ω = false then 0 else max 0 (m ω - β)))) =
        2 * z * (a_plus + x) - (g_plus + u) +
          (∑ ω, dist.prob ω * (if A ω = false then (m ω - z) ^ 2 else readGainSq β (m ω) - β ^ 2)) -
          2 * z * (∑ ω, dist.prob ω * (if A ω = false then 0 else max 0 (m ω - β))) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have ha1 : ∑ ω : Ω, dist.prob ω * (if A ω = false then m ω else t + max 0 (m ω - β)) = a_plus + x := by
        linarith
      have hg1 : ∑ ω : Ω, dist.prob ω * (if A ω = false then (m ω) ^ 2 else readGainSq β (m ω)) = g_plus + u := by
        linarith
      rw [ha1, hg1]
    have hx_u : v * z ^ 2 + (1 - v) * (2 * z * t - β ^ 2) - 2 * z * x + u = D_z * (v - w) := by
      rw [hx_eq, hu_eq]
      dsimp [D_z]
      ring
    linarith
  have hE2_nn : 0 ≤ E_2 := by
    rw [hE2_def]
    exact Finset.sum_nonneg (fun ω _ => mul_nonneg (dist.nonneg ω) (sq_nonneg _))
  have hα_nn : 0 ≤ α := by linarith
  have hχ_nn : 0 ≤ χ := by linarith
  have hs_nn : 0 ≤ s := by nlinarith
  have hE2_le : E_2 ≤ 32 * s := by
    linarith [hs_bound, mul_nonneg hα_nn ha_nn, mul_nonneg hχ_nn hg_nn]
  have hαa_le : α * a_plus ≤ s := by
    linarith [hs_bound, hE2_nn, mul_nonneg hχ_nn hg_nn]
  have hχg_le : χ * g_plus ≤ s := by
    linarith [hs_bound, hE2_nn, mul_nonneg hα_nn ha_nn]
  set S_sq : ℝ := ∑ ω, dist.prob ω * (if A ω = false then (m ω - z) ^ 2 else readGainSq β (m ω) - β ^ 2)
  set S_read : ℝ := ∑ ω, dist.prob ω * (if A ω = false then 0 else max 0 (m ω - β))
  have hSsq_nn : 0 ≤ S_sq := by
    refine Finset.sum_nonneg (fun ω _ => mul_nonneg (dist.nonneg ω) ?_)
    split_ifs
    · exact sq_nonneg _
    · exact readGainSq_sub_sq_nonneg hβ0.le hβ1 (hm ω).1 (hm ω).2
  have hSsq_le : S_sq ≤ E_2 := by
    rw [hE2_def]
    refine Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left ?_ (dist.nonneg ω))
    split_ifs
    · exact le_rfl
    · rw [sub_zero]
      exact readGainSq_sub_sq_le_sq hβ0.le hβ1 (hm ω).1 (hm ω).2
  have hSread_nn : 0 ≤ S_read := by
    refine Finset.sum_nonneg (fun ω _ => mul_nonneg (dist.nonneg ω) ?_)
    cases A ω <;> simp
  have hSread_le : 2 * z * S_read ≤ (2 / 3 : ℝ) * E_2 := by
    have hpt : ∀ ω : Ω,
        dist.prob ω * (2 * z * (if A ω = false then 0 else max 0 (m ω - β))) ≤
          dist.prob ω * ((2 / 3 : ℝ) * (m ω - if A ω = false then z else 0) ^ 2) := by
      intro ω
      refine mul_le_mul_of_nonneg_left ?_ (dist.nonneg ω)
      split_ifs
      · simp only [mul_zero]; positivity
      · rw [sub_zero]
        have hmax_le : max 0 (m ω - β) ≤ (m ω) ^ 2 / (4 * β) := by
          refine max_le (by positivity) ?_
          rw [le_div_iff₀ (by linarith)]
          have hsq : 0 ≤ (m ω - 2 * β) ^ 2 := sq_nonneg _
          linarith
        have h1 : 2 * z * max 0 (m ω - β) ≤ (z / (2 * β)) * (m ω) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left hmax_le (by linarith : 0 ≤ 2 * z)
          have heq : 2 * z * ((m ω) ^ 2 / (4 * β)) = (z / (2 * β)) * (m ω) ^ 2 := by
            field_simp [hβ0.ne']
            ring
          linarith
        have h2 : z / (2 * β) ≤ 2 / 3 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        have h3 : (z / (2 * β)) * (m ω) ^ 2 ≤ (2 / 3 : ℝ) * (m ω) ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        linarith
    have hs := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hpt ω)
    have hl : ∑ ω : Ω, dist.prob ω * (2 * z * (if A ω = false then 0 else max 0 (m ω - β))) =
        2 * z * S_read := by
      dsimp [S_read]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ω _ => by ring)
    have hr : ∑ ω : Ω, dist.prob ω * ((2 / 3 : ℝ) * (m ω - if A ω = false then z else 0) ^ 2) =
        (2 / 3 : ℝ) * E_2 := by
      rw [hE2_def, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ω _ => by ring)
    linarith [hs, hl, hr]
  have hpos_part : 2 * z * a_plus + S_sq ≤ 42 * s := by
    have hza : 2 * z * a_plus ≤ (8 / 3 : ℝ) * (α * a_plus) := by
      have hzα : 2 * z ≤ (8 / 3 : ℝ) * α := by linarith
      nlinarith
    linarith [hza, hαa_le, hSsq_le, hE2_le]
  have hneg_part : g_plus + 2 * z * S_read ≤ 42 * s := by
    have hg20 : g_plus ≤ 20 * (χ * g_plus) := by
      have h1 : (1 / 20 : ℝ) * g_plus ≤ χ * g_plus := mul_le_mul_of_nonneg_right hχ_lo.le hg_nn
      linarith
    linarith [hg20, hχg_le, hSread_le, hE2_le]
  have hDz_abs : |D_z * (v - w)| ≤ 42 * s := by
    rw [hid_eq]
    refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [mul_nonneg hz0 ha_nn, mul_nonneg hz0 hSread_nn, hSsq_nn, hg_nn]
  have hvw_bound : |v - w| ≤ 42 * s / β ^ 2 := by
    rw [abs_mul, abs_of_pos hDz_pos] at hDz_abs
    have h1 : |v - w| ≤ 42 * s / D_z := by
      rw [le_div_iff₀ hDz_pos]
      linarith
    have h2 : 42 * s / D_z ≤ 42 * s / β ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hβ0) hDz
    exact le_trans h1 h2
  have hm_mean : ∑ ω, dist.prob ω * m ω ≤ z * v + Real.sqrt (32 * s) := by
    let diff : Ω → ℝ := fun ω => m ω - if A ω = false then z else 0
    have hsplit : ∑ ω : Ω, dist.prob ω * m ω = z * v + ∑ ω : Ω, dist.prob ω * diff ω := by
      have hpt : ∀ ω : Ω, dist.prob ω * m ω =
          (if A ω = false then dist.prob ω * z else 0) + dist.prob ω * diff ω := by
        intro ω
        dsimp [diff]
        split_ifs <;> ring
      simp_rw [hpt, Finset.sum_add_distrib]
      have hf : ∑ ω : Ω, (if A ω = false then dist.prob ω * z else 0) = z * v := by
        rw [← Finset.sum_filter]
        dsimp [v]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun ω _ => by ring)
      rw [hf]
    have hcs := finDist_cauchy_schwarz dist diff (fun _ => 1)
    simp_rw [mul_one, one_pow, mul_one] at hcs
    rw [dist.sum_one, mul_one, ← hE2_def] at hcs
    have hdiff_le : ∑ ω : Ω, dist.prob ω * diff ω ≤ Real.sqrt (32 * s) := by
      have h1 : ∑ ω : Ω, dist.prob ω * diff ω ≤ |∑ ω : Ω, dist.prob ω * diff ω| := le_abs_self _
      have h2 : |∑ ω : Ω, dist.prob ω * diff ω| ≤ Real.sqrt (32 * s) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (le_trans hcs hE2_le)
      exact le_trans h1 h2
    linarith [hsplit, hdiff_le]
  exact ⟨hDz, hid_eq, hvw_bound, hm_mean⟩

/-- **FI3**: Two-stage early pilot release rule with `P_0 = ⌈3L/4⌉` or `L` pilots:
`P_0 ≤ L`, remaining budget `⌊L/4⌋ ≤ L - P_0`, nonrelease tail `exp(-3 x_L / 64) < 0.003` for
`x_L > 128`, and exponential risk bound `≤ C_0 Δ(L)`. -/
theorem fi3_two_stage_pilot_release :
    (∀ L : ℕ, 8 ≤ L →
      let P_0 : ℕ := Nat.ceil ((3 * (L : ℝ)) / 4)
      P_0 ≤ L ∧ L / 4 ≤ L - P_0) ∧
    (∀ x_L : ℝ, 128 < x_L → Real.exp (-(3 * x_L / 64)) < 0.003) ∧
    (∀ (L : ℕ) (Γ u_M : ℝ) (M : ℕ) (v : ℕ → ℝ),
      8 ≤ L → 0 ≤ Γ → 0 < u_M →
      let P_0 : ℕ := Nat.ceil ((3 * (L : ℝ)) / 4)
      let s_0 : ℝ := (P_0 : ℝ) * Γ
      let x_L : ℝ := (L : ℝ) * Γ * u_M ^ 2
      128 < x_L →
      v 1 = u_M →
      (∀ j ∈ Finset.Icc 1 (M / 2), 2 * (j : ℝ) * u_M / Real.pi ≤ v j) →
      ∀ j ∈ Finset.Icc 1 (M / 2),
        2 * x_L ≤ 3 * s_0 * (v j) ^ 2 ∧
        Real.exp (-3 * s_0 * (v j) ^ 2) ≤ Real.exp (-2 * x_L)) ∧
    (∀ (p_nonrel Δ_L rel_err full_risk : ℝ),
      0 ≤ p_nonrel → p_nonrel ≤ 0.003 → 0 ≤ Δ_L →
      rel_err ≤ 8 * Δ_L →
      full_risk ≤ rel_err + p_nonrel * Δ_L →
      full_risk ≤ 9 * Δ_L) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L hL P_0
    have hceil_lt : (P_0 : ℝ) < 3 * (L : ℝ) / 4 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h4P_lt : (4 * P_0 : ℕ) < 3 * L + 4 := by
      have hreal : ((4 * P_0 : ℕ) : ℝ) < ((3 * L + 4 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hreal
    have hmod : L = 4 * (L / 4) + L % 4 := (Nat.div_add_mod L 4).symm
    have hmod_lt : L % 4 < 4 := Nat.mod_lt L (by norm_num)
    omega
  · intro x_L hxL
    have hexp_sum := Real.sum_le_exp_of_nonneg (x := (6 : ℝ)) (by norm_num) 14
    have hnum : (1000 / 3 : ℝ) < ∑ i ∈ Finset.range 14, (6 : ℝ) ^ i / (i.factorial : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num
    have hexp6 : (1000 / 3 : ℝ) < Real.exp 6 := lt_of_lt_of_le hnum hexp_sum
    have hexp_pos : 0 < Real.exp 6 := Real.exp_pos 6
    have hm6 : Real.exp (-6) < 0.003 := by
      rw [Real.exp_neg, inv_eq_one_div, div_lt_iff₀ hexp_pos]
      linarith
    have harg : -(3 * x_L / 64) ≤ -6 := by linarith
    exact lt_of_le_of_lt (Real.exp_le_exp.mpr harg) hm6
  · intro L Γ u_M M v _hL hΓ _huM P_0 s_0 x_L hxL hv1 hv j hj
    have hj_ge1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hP0_ge : (3 * (L : ℝ)) / 4 ≤ (P_0 : ℝ) := Nat.le_ceil _
    have hs0_ge : (3 / 4 : ℝ) * ((L : ℝ) * Γ) ≤ s_0 := by
      dsimp [s_0]
      nlinarith
    have h2x_le : 2 * x_L ≤ 3 * s_0 * (v j) ^ 2 := by
      by_cases hj1 : j = 1
      · subst hj1
        rw [hv1]
        have h1 : (9 / 4 : ℝ) * x_L ≤ 3 * s_0 * u_M ^ 2 := by
          dsimp [x_L]
          have hmul := mul_le_mul_of_nonneg_right hs0_ge (sq_nonneg u_M)
          linarith
        have hx_nn : 0 ≤ x_L := by positivity
        linarith
      · have hj2 : 2 ≤ j := by omega
        have hj_real : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
        have hvj := hv j hj
        have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
        have hvj_nn : 0 ≤ 2 * (j : ℝ) * u_M / Real.pi :=
          div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg j)) _huM.le)
            Real.pi_pos.le
        have hv_sq : 4 * (j : ℝ) ^ 2 * u_M ^ 2 / Real.pi ^ 2 ≤ (v j) ^ 2 := by
          have hsq := pow_le_pow_left₀ hvj_nn hvj 2
          have hid : (2 * (j : ℝ) * u_M / Real.pi) ^ 2 = 4 * (j : ℝ) ^ 2 * u_M ^ 2 / Real.pi ^ 2 := by
            ring
          linarith
        have hpi_sq : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos]
        have hj_sq : (4 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
        have hcoef_ge : (9 / 4 : ℝ) ≤ 9 * (j : ℝ) ^ 2 / Real.pi ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos Real.pi_pos)]
          nlinarith
        have hnum_ge : (9 / 4 : ℝ) * x_L ≤ (9 * (j : ℝ) ^ 2 / Real.pi ^ 2) * x_L :=
          mul_le_mul_of_nonneg_right hcoef_ge (by positivity)
        have hrhs_ge : (9 * (j : ℝ) ^ 2 / Real.pi ^ 2) * x_L ≤ 3 * s_0 * (v j) ^ 2 := by
          have h1 : 3 * ((3 / 4 : ℝ) * ((L : ℝ) * Γ)) * (4 * (j : ℝ) ^ 2 * u_M ^ 2 / Real.pi ^ 2) =
              (9 * (j : ℝ) ^ 2 / Real.pi ^ 2) * x_L := by
            dsimp [x_L]
            field_simp [Real.pi_pos.ne']
            ring
          have h2 : 3 * ((3 / 4 : ℝ) * ((L : ℝ) * Γ)) * (4 * (j : ℝ) ^ 2 * u_M ^ 2 / Real.pi ^ 2) ≤
              3 * s_0 * (v j) ^ 2 := by
            have hA : (3 / 4 : ℝ) * ((L : ℝ) * Γ) ≤ s_0 := hs0_ge
            have hB : 4 * (j : ℝ) ^ 2 * u_M ^ 2 / Real.pi ^ 2 ≤ (v j) ^ 2 := hv_sq
            nlinarith [mul_nonneg (Nat.cast_nonneg L) hΓ, Real.pi_pos]
          linarith
        linarith
    exact ⟨h2x_le, Real.exp_le_exp.mpr (by linarith)⟩
  · intro p_nonrel Δ_L rel_err full_risk hp0 hp1 hΔ hrel hfull
    nlinarith

/-- **FI4**: Matching two-regime construction for free interleaving (`FI1` upper bound):
no-panel fallback via `SC7` when `(z - λ)_+^2` or `f_n(L)` is large, and `FI3` early release +
shifted stop weight `w' = w + (z^2 Δ̄ + (z - λ)_+^2) / (z^2 - β^2) ≤ w + 5 / 28` using
positive deployment reserve `q + 0.003 / 2 < e_* - γ`. -/
theorem fi4_free_interleaving_construction
    (β z lam w u barDelta q e_star gamma : ℝ)
    (hβ0 : 0 < β) (hz_lo : 11 * β / 10 ≤ z) (hz_hi : z ≤ 4 * β / 3)
    (hlamβ : β ≤ lam) (hΔ0 : 0 ≤ barDelta) (hΔ_ub : barDelta ≤ 1 / 64)
    (hq : q ≤ e_star - gamma - 0.025)
    (hu_eq : u = β ^ 2 + w * (z ^ 2 - β ^ 2)) :
    let w' : ℝ := w + (z ^ 2 * barDelta + (max 0 (z - lam)) ^ 2) / (z ^ 2 - β ^ 2)
    w ≤ w' ∧ w' ≤ w + 5 / 28 ∧
    (1 - w') * β ^ 2 + w' * z ^ 2 - z ^ 2 * barDelta - (max 0 (z - lam)) ^ 2 = u ∧
    q + 0.003 / 2 < e_star - gamma := by
  intro w'
  have hzβ : β < z := by linarith
  have hden_pos : 0 < z ^ 2 - β ^ 2 := by nlinarith
  have hnum_nn : 0 ≤ z ^ 2 * barDelta + (max 0 (z - lam)) ^ 2 := by positivity
  have hw_le : w ≤ w' := by
    dsimp [w']
    linarith [div_nonneg hnum_nn hden_pos.le]
  have hmax_le : (max 0 (z - lam)) ^ 2 ≤ (z - β) ^ 2 := by
    have h1 : max 0 (z - lam) ≤ z - β := max_le (by linarith) (by linarith)
    have h2 : 0 ≤ max 0 (z - lam) := le_max_left _ _
    exact pow_le_pow_left₀ h2 h1 2
  have hw_ub : w' ≤ w + 5 / 28 := by
    dsimp [w']
    have hnum_le : z ^ 2 * barDelta + (max 0 (z - lam)) ^ 2 ≤
        z ^ 2 / 64 + (z - β) ^ 2 := by
      have h1 : z ^ 2 * barDelta ≤ z ^ 2 * (1 / 64) :=
        mul_le_mul_of_nonneg_left hΔ_ub (sq_nonneg z)
      linarith
    have hpoly : 0 ≤ (4 * β - 3 * z) * (125 * z - 132 * β) := by
      have ha : 0 ≤ 4 * β - 3 * z := by linarith
      have hb : 0 ≤ 125 * z - 132 * β := by linarith
      exact mul_nonneg ha hb
    have hnum_528 : z ^ 2 / 64 + (z - β) ^ 2 ≤ (5 / 28 : ℝ) * (z ^ 2 - β ^ 2) := by
      have hid : 448 * ((5 / 28 : ℝ) * (z ^ 2 - β ^ 2) - (z ^ 2 / 64 + (z - β) ^ 2)) =
          (4 * β - 3 * z) * (125 * z - 132 * β) := by ring
      linarith [hid, hpoly]
    have hdiv : (z ^ 2 * barDelta + (max 0 (z - lam)) ^ 2) / (z ^ 2 - β ^ 2) ≤ 5 / 28 := by
      rw [div_le_iff₀ hden_pos]
      linarith
    linarith
  have hu_cover : (1 - w') * β ^ 2 + w' * z ^ 2 - z ^ 2 * barDelta - (max 0 (z - lam)) ^ 2 = u := by
    dsimp [w']
    rw [hu_eq]
    field_simp [hden_pos.ne']
    ring
  exact ⟨hw_le, hw_ub, hu_cover, by linarith⟩

private lemma fi5_part1_asymptotic
    (Δ_C2 : ℕ → ℝ) (c_Δ C_Δ : ℝ) (hcΔ : 0 < c_Δ) (_hCΔ : 0 < C_Δ)
    (hΔ_nn : ∀ k, 0 ≤ Δ_C2 k)
    (hΔ_anti : ∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → Δ_C2 k₂ ≤ Δ_C2 k₁)
    (hΔ_at_half : ∀ (L P : ℕ), 2048 ≤ L → L ≤ 2 * P →
      Δ_C2 P ≤ C_Δ / ((L : ℝ) * Real.sqrt (Real.log (L : ℝ))))
    (hΔ_cutoff : ∀ L : ℕ, 2048 ≤ L →
      let j_cut : ℕ := Nat.floor (3 * (L : ℝ) * Real.log (Real.log (L : ℝ)) / Real.log (L : ℝ))
      c_Δ * ((Real.log (L : ℝ)) ^ 2 * Real.sqrt (Real.log (L : ℝ)) / (L : ℝ)) ≤
        Δ_C2 (L - j_cut)) :
    ∀ L : ℕ, 2048 ≤ L →
      let j₀ : ℕ := Nat.floor ((L : ℝ) * Real.log (Real.log (L : ℝ)) / Real.log (L : ℝ))
      let j_cut : ℕ := Nat.floor (3 * (L : ℝ) * Real.log (Real.log (L : ℝ)) / Real.log (L : ℝ))
      let f_free : ℝ := logDepthPenalty L L + Δ_C2 L
      let f_pool : ℝ := sharedCapB L 0 L Δ_C2
      let order_free : ℝ := Real.log (L : ℝ) / (L : ℝ)
      let order_pool : ℝ := (Real.log (L : ℝ)) ^ 2 / ((L : ℝ) * Real.log (Real.log (L : ℝ)))
      1 ≤ j₀ ∧ j₀ ≤ L ∧ j_cut ≤ L ∧
      order_free ≤ f_free ∧
      f_free ≤ (2 + C_Δ) * order_free ∧
      min (1 / 6 : ℝ) c_Δ * order_pool ≤ f_pool ∧
      f_pool ≤ (2 + C_Δ) * order_pool := by
  have hexp2_lt74 : Real.exp 2 < (7.4 : ℝ) := by
    have h1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hlog2048_gt : (7.6 : ℝ) < Real.log (2048 : ℝ) := by
    have h2048 : (2048 : ℝ) = 2 ^ 11 := by norm_num
    rw [h2048, Real.log_pow]
    have hl2 := log_two_tight_bounds.1
    push_cast
    linarith
  intro L hL j₀ j_cut f_free f_pool order_free order_pool
  have hL_real : (2048 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hL_ge1 : (1 : ℕ) ≤ L := by omega
  have hlogL_gt_76 : (7.6 : ℝ) < Real.log (L : ℝ) := by
    have hle : Real.log (2048 : ℝ) ≤ Real.log (L : ℝ) :=
      Real.log_le_log (by norm_num) hL_real
    linarith
  have hlogL_gt_exp2 : Real.exp 2 < Real.log (L : ℝ) := by linarith
  set v : ℝ := Real.log (L : ℝ)
  set u : ℝ := Real.log v
  have hv_gt_4 : 4 < v := by linarith
  have hu_gt_2 : 2 < u := by
    rw [show (2 : ℝ) = Real.log (Real.exp 2) by rw [Real.log_exp]]
    exact Real.log_lt_log (Real.exp_pos 2) hlogL_gt_exp2
  have hexp_u_taylor : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ v := by
    have hs := Real.sum_le_exp_of_nonneg (x := u) (by linarith) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
    rw [Real.exp_log (by linarith)] at hs
    linarith
  have hu3_lt_v : 3 * u < v := by
    have hpoly : 0 < (u - 2) * (u ^ 2 + 5 * u - 2) + 2 := by nlinarith
    linarith
  have hexp_v_taylor : 1 + v + v ^ 2 / 2 + v ^ 3 / 6 ≤ (L : ℝ) := by
    have hs := Real.sum_le_exp_of_nonneg (x := v) (by linarith) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
    rw [Real.exp_log hL_pos] at hs
    linarith
  have hvsq_lt_L : v ^ 2 < (L : ℝ) := by
    have hpoly : 0 < (v - 3) * v ^ 2 + 6 * v + 6 := by nlinarith
    linarith
  have h4v_lt_L : 4 * v < (L : ℝ) := by
    have hpoly : 0 < (v - 4) * (v ^ 2 + 7 * v + 10) + 46 := by nlinarith
    linarith
  have hv_lt_sqrtL : v < Real.sqrt (L : ℝ) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ v)]
    exact Real.sqrt_lt_sqrt (sq_nonneg v) hvsq_lt_L
  have hsqrtL_lt_Ldiv : Real.sqrt (L : ℝ) < (L : ℝ) / v := by
    rw [lt_div_iff₀ (by linarith)]
    have h1 : Real.sqrt (L : ℝ) * v < Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) :=
      mul_lt_mul_of_pos_left hv_lt_sqrtL (Real.sqrt_pos.mpr hL_pos)
    rw [Real.mul_self_sqrt hL_pos.le] at h1
    exact h1
  have hx₀_ge_2sqrt : 2 * Real.sqrt (L : ℝ) ≤ (L : ℝ) * u / v := by
    have h1 : 2 * Real.sqrt (L : ℝ) ≤ 2 * ((L : ℝ) / v) := by linarith
    have h2 : 2 * ((L : ℝ) / v) = (L : ℝ) * 2 / v := by ring
    have h3 : (L : ℝ) * 2 / v ≤ (L : ℝ) * u / v :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu_gt_2.le hL_pos.le) (by linarith)
    linarith
  have hx₀_ge_8 : (8 : ℝ) ≤ (L : ℝ) * u / v := by
    have hLv : (4 : ℝ) < (L : ℝ) / v := (lt_div_iff₀ (by linarith)).mpr h4v_lt_L
    have hid : (L : ℝ) * u / v = ((L : ℝ) / v) * u := by ring
    rw [hid]
    nlinarith [hu_gt_2, hLv]
  have hx₀_ge_4 : (4 : ℝ) ≤ (L : ℝ) * u / v := by linarith [hx₀_ge_8]
  have hj₀_ge_half : ((L : ℝ) * u / v) / 2 ≤ (j₀ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((L : ℝ) * u / v)
    linarith
  have hj₀_le : (j₀ : ℝ) ≤ (L : ℝ) * u / v := Nat.floor_le (by positivity)
  have hj₀_ge_sqrt : Real.sqrt (L : ℝ) ≤ (j₀ : ℝ) := by linarith [hx₀_ge_2sqrt, hj₀_ge_half]
  have hj₀_ge1_real : (1 : ℝ) ≤ (j₀ : ℝ) := by linarith [hj₀_ge_half, hx₀_ge_4]
  have hj₀_ge1 : 1 ≤ j₀ := by exact_mod_cast hj₀_ge1_real
  have hj₀_le_L_real : (j₀ : ℝ) ≤ (L : ℝ) / 3 := by
    have h1 : (L : ℝ) * u / v ≤ (L : ℝ) / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith [hu3_lt_v, hL_pos]
    linarith [hj₀_le, h1]
  have hj₀_le_L : j₀ ≤ L := by exact_mod_cast (by linarith [hj₀_le_L_real, hL_pos] : (j₀ : ℝ) ≤ (L : ℝ))
  have hjcut_le_real : (j_cut : ℝ) ≤ 3 * (L : ℝ) * u / v := Nat.floor_le (by positivity)
  have hjcut_le_L_real : (j_cut : ℝ) ≤ (L : ℝ) := by
    have h1 : 3 * (L : ℝ) * u / v ≤ (L : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [hu3_lt_v, hL_pos]
    linarith [hjcut_le_real, h1]
  have hjcut_le_L : j_cut ≤ L := by exact_mod_cast hjcut_le_L_real
  have hjcut_ge_half : Real.sqrt (L : ℝ) ≤ (j_cut : ℝ) := by
    have h1 : (L : ℝ) * u / v ≤ 3 * (L : ℝ) * u / v - 1 := by
      have h3 : (3 * (L : ℝ) * u / v) = 3 * ((L : ℝ) * u / v) := by ring
      linarith [hx₀_ge_4]
    have hlt := Nat.lt_floor_add_one (3 * (L : ℝ) * u / v)
    linarith [hx₀_ge_2sqrt, h1, hlt]
  have hlog_sqrtL : v / 2 = Real.log (Real.sqrt (L : ℝ)) := by
    have hsq : Real.log (Real.sqrt (L : ℝ) ^ 2) = v := by rw [Real.sq_sqrt hL_pos.le]
    rw [Real.log_pow] at hsq
    push_cast at hsq
    linarith
  have hjcut_ge1_real : (1 : ℝ) ≤ (j_cut : ℝ) := by linarith [hx₀_ge_2sqrt, hjcut_ge_half, hx₀_ge_4]
  have hjcut_ge1 : 1 ≤ j_cut := by exact_mod_cast hjcut_ge1_real
  have hf_free_lo : order_free ≤ f_free := by
    have hm : min L (max 1 L) = L := by omega
    have hpen : logDepthPenalty L L = (1 + v) / (L : ℝ) := by
      unfold logDepthPenalty
      rw [hm]
    have h1 : order_free ≤ logDepthPenalty L L := by
      dsimp [order_free]
      rw [hpen]
      exact div_le_div_of_nonneg_right (by linarith) hL_pos.le
    linarith [hΔ_nn L, h1]
  have hf_free_hi : f_free ≤ (2 + C_Δ) * order_free := by
    have hm : min L (max 1 L) = L := by omega
    have hpen : logDepthPenalty L L = (1 + v) / (L : ℝ) := by
      unfold logDepthPenalty
      rw [hm]
    have hpen_ub : logDepthPenalty L L ≤ 2 * order_free := by
      dsimp [order_free]
      rw [hpen, mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) hL_pos.le
    have hΔ_ub := hΔ_at_half L L hL (by omega)
    have hsqrt_v_ge : 1 ≤ Real.sqrt v := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    have hden_ge : (L : ℝ) ≤ (L : ℝ) * Real.sqrt v := le_mul_of_one_le_right hL_pos.le hsqrt_v_ge
    have hΔ_ord : Δ_C2 L ≤ C_Δ * order_free := by
      have h1 : C_Δ / ((L : ℝ) * Real.sqrt v) ≤ C_Δ / (L : ℝ) :=
        div_le_div_of_nonneg_left _hCΔ.le hL_pos hden_ge
      have h2 : C_Δ / (L : ℝ) ≤ C_Δ * (v / (L : ℝ)) := by
        have hv1 : 1 ≤ v := by linarith
        have hnum : C_Δ ≤ C_Δ * v := le_mul_of_one_le_right _hCΔ.le hv1
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right hnum hL_pos.le
      exact le_trans hΔ_ub (le_trans h1 h2)
    dsimp [f_free]
    linarith [hpen_ub, hΔ_ord]
  have hf_pool_hi : f_pool ≤ (2 + C_Δ) * order_pool := by
    have hu_pos : 0 < u := by linarith only [hu_gt_2]
    have hv_pos : 0 < v := by linarith only [hv_gt_4]
    have hord_nn : 0 ≤ order_pool := by
      dsimp [order_pool, u, v]
      exact div_nonneg (sq_nonneg v) (mul_nonneg hL_pos.le hu_pos.le)
    have hB : f_pool ≤ logDepthPenalty L j₀ + Δ_C2 (L - j₀) := sharedCapB_le hj₀_le_L
    have hmin_eq : min L (max 1 j₀) = j₀ := by omega
    have hpen_j0 : logDepthPenalty L j₀ = (1 + Real.log (j₀ : ℝ)) / (j₀ : ℝ) := by
      unfold logDepthPenalty
      rw [hmin_eq]
    have hpen_ub : logDepthPenalty L j₀ ≤ 2 * order_pool := by
      rw [hpen_j0]
      have hlog3 : 1 < Real.log 3 := by linarith only [log_three_tight_bounds.1]
      have hj₀_log : 1 + Real.log (j₀ : ℝ) ≤ v := by
        have h1 : (j₀ : ℝ) ≤ (L : ℝ) / 3 := hj₀_le_L_real
        have h2 : Real.log (j₀ : ℝ) ≤ Real.log ((L : ℝ) / 3) :=
          Real.log_le_log (by linarith only [hj₀_ge1_real]) h1
        rw [Real.log_div hL_pos.ne' (by norm_num)] at h2
        linarith only [h2, hlog3]
      have hj₀_ge_78 : (7 / 8 : ℝ) * ((L : ℝ) * u / v) ≤ (j₀ : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((L : ℝ) * u / v)
        linarith only [hx₀_ge_8, hlt]
      have heq_ord : v / ((7 / 8 : ℝ) * ((L : ℝ) * u / v)) = (8 / 7 : ℝ) * order_pool := by
        dsimp [order_pool, u, v]
        field_simp [hL_pos.ne', hv_pos.ne', hu_pos.ne']
      have h78_pos : 0 < (7 / 8 : ℝ) * ((L : ℝ) * u / v) :=
        mul_pos (by norm_num) (div_pos (mul_pos hL_pos hu_pos) hv_pos)
      have hdiv1 : (1 + Real.log (j₀ : ℝ)) / (j₀ : ℝ) ≤ v / ((7 / 8 : ℝ) * ((L : ℝ) * u / v)) :=
        div_le_div₀ hv_pos.le hj₀_log h78_pos hj₀_ge_78
      linarith only [hdiv1, heq_ord, hord_nn]
    have hrem_ge : L ≤ 2 * (L - j₀) := by
      have h1 : (j₀ : ℝ) ≤ (L : ℝ) / 2 := by linarith only [hj₀_le_L_real, hL_pos]
      have h2 : 2 * j₀ ≤ L := by exact_mod_cast (by linarith only [h1] : (2 * j₀ : ℝ) ≤ (L : ℝ))
      omega
    have hΔ_ub := hΔ_at_half L (L - j₀) hL hrem_ge
    have hΔ_ord : Δ_C2 (L - j₀) ≤ C_Δ * order_pool := by
      have hsqrt_v : 2 ≤ Real.sqrt v := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by linarith only [hv_gt_4])
      have huv : u ≤ v := by linarith only [hu3_lt_v, hu_gt_2]
      have hden : (L : ℝ) * u ≤ (L : ℝ) * v * Real.sqrt v := by
        have h2v : (2 : ℝ) ≤ Real.sqrt v := hsqrt_v
        have h1 : u ≤ v * Real.sqrt v := by
          have hm : u ≤ v * 1 := by linarith only [huv]
          exact le_trans hm (mul_le_mul_of_nonneg_left (by linarith only [h2v]) hv_pos.le)
        have hmL := mul_le_mul_of_nonneg_left h1 hL_pos.le
        linarith only [hmL]
      have hord_ge : 1 / ((L : ℝ) * Real.sqrt v) ≤ order_pool := by
        dsimp [order_pool, u, v]
        have hsv_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
        rw [div_le_div_iff₀ (mul_pos hL_pos hsv_pos) (mul_pos hL_pos hu_pos)]
        have hv1 : 1 ≤ v := by linarith only [hv_gt_4]
        have hvs : v * Real.sqrt v ≤ v ^ 2 * Real.sqrt v :=
          mul_le_mul_of_nonneg_right (by have := le_mul_of_one_le_left hv_pos.le hv1; linarith only [this])
            (Real.sqrt_nonneg _)
        have hLv : (L : ℝ) * (v * Real.sqrt v) ≤ (L : ℝ) * (v ^ 2 * Real.sqrt v) :=
          mul_le_mul_of_nonneg_left hvs hL_pos.le
        linarith only [hden, hLv]
      have hmul := mul_le_mul_of_nonneg_left hord_ge _hCΔ.le
      have h_eq : C_Δ * (1 / ((L : ℝ) * Real.sqrt v)) = C_Δ / ((L : ℝ) * Real.sqrt v) := by ring
      linarith only [hΔ_ub, hmul, h_eq]
    linarith only [hB, hpen_ub, hΔ_ord]
  have hf_pool_lo : min (1 / 6 : ℝ) c_Δ * order_pool ≤ f_pool := by
    have hu_pos : 0 < u := by linarith only [hu_gt_2]
    have hv_pos : 0 < v := by linarith only [hv_gt_4]
    have hord_nn : 0 ≤ order_pool := by
      dsimp [order_pool, u, v]
      exact div_nonneg (sq_nonneg v) (mul_nonneg hL_pos.le hu_pos.le)
    obtain ⟨j, hj_le, hj_eq⟩ := exists_sharedCapB_minimizer L 0 L Δ_C2
    simp only [Nat.sub_zero] at hj_eq
    have hj_le_L : j ≤ L := by omega
    dsimp [f_pool]
    rw [hj_eq]
    by_cases hj_cut : j ≤ j_cut
    · have hpen_le : min (1 / 6 : ℝ) c_Δ * order_pool ≤ logDepthPenalty L j := by
        by_cases hj0 : j = 0
        · subst hj0
          have hpen0 : logDepthPenalty L 0 = 1 := by
            unfold logDepthPenalty
            have hm : min L (max 1 0) = 1 := by omega
            rw [hm]
            simp only [Nat.cast_one, Real.log_one, add_zero, div_one]
          have hord_le1 : order_pool ≤ 1 := by
            dsimp [order_pool, u, v]
            rw [div_le_one (mul_pos hL_pos hu_pos)]
            have h1 : v ^ 2 ≤ (L : ℝ) := hvsq_lt_L.le
            have h2 : (L : ℝ) * 1 ≤ (L : ℝ) * u := mul_le_mul_of_nonneg_left (by linarith only [hu_gt_2]) hL_pos.le
            linarith only [h1, h2]
          have hmin_le1 : min (1 / 6 : ℝ) c_Δ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
          have hm1 : min (1 / 6 : ℝ) c_Δ * order_pool ≤ 1 * 1 :=
            mul_le_mul hmin_le1 hord_le1 hord_nn zero_le_one
          linarith only [hpen0, hm1]
        · have hj_ge1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
          have hanti := logDepthPenalty_antitone hL_ge1 hj_cut
          have hmin_eq : min L (max 1 j_cut) = j_cut := by omega
          have hpen_cut : logDepthPenalty L j_cut = (1 + Real.log (j_cut : ℝ)) / (j_cut : ℝ) := by
            unfold logDepthPenalty
            rw [hmin_eq]
          have hlog_cut : v / 2 ≤ 1 + Real.log (j_cut : ℝ) := by
            have h1 : Real.log (Real.sqrt (L : ℝ)) ≤ Real.log (j_cut : ℝ) :=
              Real.log_le_log (Real.sqrt_pos.mpr hL_pos) hjcut_ge_half
            linarith only [hlog_sqrtL, h1]
          have hjcut_pos : (0 : ℝ) < (j_cut : ℝ) := Nat.cast_pos.mpr hjcut_ge1
          have hdiv_cut : (v / 2) / (3 * (L : ℝ) * u / v) ≤ (1 + Real.log (j_cut : ℝ)) / (j_cut : ℝ) :=
            div_le_div₀ (by linarith only [hv_pos, hlog_cut]) hlog_cut hjcut_pos hjcut_le_real
          have hid : (v / 2) / (3 * (L : ℝ) * u / v) = (1 / 6 : ℝ) * order_pool := by
            dsimp [order_pool, u, v]
            field_simp [hL_pos.ne', hv_pos.ne', hu_pos.ne']
            ring
          have hmin_le : min (1 / 6 : ℝ) c_Δ * order_pool ≤ (1 / 6 : ℝ) * order_pool :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hord_nn
          linarith only [hanti, hpen_cut, hdiv_cut, hid, hmin_le]
      linarith only [hΔ_nn (L - j), hpen_le]
    · have hj_gt : j_cut < j := lt_of_not_ge hj_cut
      have hrem_le : L - j ≤ L - j_cut := Nat.sub_le_sub_left hj_gt.le L
      have hΔ_ge := le_trans (hΔ_cutoff L hL) (hΔ_anti hrem_le)
      change c_Δ * (v ^ 2 * Real.sqrt v / (L : ℝ)) ≤ Δ_C2 (L - j) at hΔ_ge
      have hord_ge : order_pool ≤ v ^ 2 * Real.sqrt v / (L : ℝ) := by
        dsimp [order_pool, u, v]
        rw [div_le_div_iff₀ (mul_pos hL_pos hu_pos) hL_pos]
        have hsv : 1 ≤ Real.sqrt v := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hv_gt_4])
        have h1 : 1 ≤ Real.sqrt v * u :=
          le_trans (by norm_num) (mul_le_mul hsv hu_gt_2.le (by norm_num) (Real.sqrt_nonneg _))
        have h2 : v ^ 2 * 1 ≤ v ^ 2 * (Real.sqrt v * u) := mul_le_mul_of_nonneg_left h1 (sq_nonneg v)
        have hmL := mul_le_mul_of_nonneg_left h2 hL_pos.le
        linarith only [hmL]
      have hcΔ_le : min (1 / 6 : ℝ) c_Δ * order_pool ≤ c_Δ * order_pool :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hord_nn
      have hmul := mul_le_mul_of_nonneg_left hord_ge hcΔ.le
      have hpen_pos := logDepthPenalty_pos hL_ge1 j
      linarith only [hΔ_ge, hcΔ_le, hmul, hpen_pos]
  exact ⟨hj₀_ge1, hj₀_le_L, hjcut_le_L, hf_free_lo, hf_free_hi, hf_pool_lo, hf_pool_hi⟩

private lemma fi5_part2_tendsto :
    Filter.Tendsto
      (fun L : ℕ =>
        ((Real.log (L : ℝ)) ^ 2 / ((L : ℝ) * Real.log (Real.log (L : ℝ)))) /
          (Real.log (L : ℝ) / (L : ℝ)))
      Filter.atTop Filter.atTop := by
  have hlog2048_gt : (7.6 : ℝ) < Real.log (2048 : ℝ) := by
    have h2048 : (2048 : ℝ) = 2 ^ 11 := by norm_num
    rw [h2048, Real.log_pow]
    have hl2 := log_two_tight_bounds.1
    push_cast
    linarith
  rw [Filter.tendsto_atTop_atTop]
  intro M
  let B : ℝ := max 2 (2 * M)
  refine ⟨max 2048 (Nat.ceil (Real.exp (Real.exp B))), fun L hL => ?_⟩
  have hL_2048 : 2048 ≤ L := le_trans (le_max_left _ _) hL
  have hL_exp : Nat.ceil (Real.exp (Real.exp B)) ≤ L := le_trans (le_max_right _ _) hL
  have hL_real : (2048 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_2048
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hL_exp_real : Real.exp (Real.exp B) ≤ (L : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hL_exp)
  have hlog2048_gt' : (7.6 : ℝ) < Real.log (L : ℝ) := by
    have h1 : Real.log (2048 : ℝ) ≤ Real.log (L : ℝ) := Real.log_le_log (by norm_num) hL_real
    linarith
  have hexpB_le_logL : Real.exp B ≤ Real.log (L : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hL_exp_real
    rwa [Real.log_exp] at h1
  have hB_le_llL : B ≤ Real.log (Real.log (L : ℝ)) := by
    have h1 := Real.log_le_log (Real.exp_pos B) hexpB_le_logL
    rwa [Real.log_exp] at h1
  set u : ℝ := Real.log (Real.log (L : ℝ))
  have hB_ge2 : 2 ≤ B := le_max_left _ _
  have hu_ge2 : 2 ≤ u := le_trans hB_ge2 hB_le_llL
  have hu_pos : 0 < u := by linarith
  have hs := Real.sum_le_exp_of_nonneg (x := u) hu_pos.le 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
  rw [Real.exp_log (by linarith)] at hs
  have hratio_eq :
      ((Real.log (L : ℝ)) ^ 2 / ((L : ℝ) * u)) / (Real.log (L : ℝ) / (L : ℝ)) =
        Real.log (L : ℝ) / u := by
    field_simp [hL_pos.ne', (by linarith : Real.log (L : ℝ) ≠ 0), hu_pos.ne']
  rw [hratio_eq]
  have hsq_le : u ^ 2 / 2 ≤ Real.log (L : ℝ) := by linarith
  have hdiv_ge : u / 2 ≤ Real.log (L : ℝ) / u := by
    rw [le_div_iff₀ hu_pos]
    have hid : u / 2 * u = u ^ 2 / 2 := by ring
    linarith [hid, hsq_le]
  have hB_M : M ≤ B / 2 := by
    have h1 : 2 * M ≤ B := le_max_right _ _
    linarith
  linarith

/-- **FI5**: Strict scheduling separation between free interleaving `Θ((ln L)/L)` and
ordered pooling `Θ((ln L)^2 / (L ln ln L))` at the same path cap (`G = C_2`, clean bank,
`Γ = (ln L)/L`, `λ = 1`). -/
theorem fi5_strict_scheduling_separation
    (Δ_C2 : ℕ → ℝ) (c_Δ C_Δ : ℝ) (hcΔ : 0 < c_Δ) (hCΔ : 0 < C_Δ)
    (hΔ_nn : ∀ k, 0 ≤ Δ_C2 k)
    (hΔ_anti : ∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → Δ_C2 k₂ ≤ Δ_C2 k₁)
    (hΔ_at_half : ∀ (L P : ℕ), 2048 ≤ L → L ≤ 2 * P →
      Δ_C2 P ≤ C_Δ / ((L : ℝ) * Real.sqrt (Real.log (L : ℝ))))
    (hΔ_cutoff : ∀ L : ℕ, 2048 ≤ L →
      let j_cut : ℕ := Nat.floor (3 * (L : ℝ) * Real.log (Real.log (L : ℝ)) / Real.log (L : ℝ))
      c_Δ * ((Real.log (L : ℝ)) ^ 2 * Real.sqrt (Real.log (L : ℝ)) / (L : ℝ)) ≤
        Δ_C2 (L - j_cut)) :
    (∀ L : ℕ, 2048 ≤ L →
      let j₀ : ℕ := Nat.floor ((L : ℝ) * Real.log (Real.log (L : ℝ)) / Real.log (L : ℝ))
      let j_cut : ℕ := Nat.floor (3 * (L : ℝ) * Real.log (Real.log (L : ℝ)) / Real.log (L : ℝ))
      let f_free : ℝ := logDepthPenalty L L + Δ_C2 L
      let f_pool : ℝ := sharedCapB L 0 L Δ_C2
      let order_free : ℝ := Real.log (L : ℝ) / (L : ℝ)
      let order_pool : ℝ := (Real.log (L : ℝ)) ^ 2 / ((L : ℝ) * Real.log (Real.log (L : ℝ)))
      1 ≤ j₀ ∧ j₀ ≤ L ∧ j_cut ≤ L ∧
      order_free ≤ f_free ∧
      f_free ≤ (2 + C_Δ) * order_free ∧
      min (1 / 6 : ℝ) c_Δ * order_pool ≤ f_pool ∧
      f_pool ≤ (2 + C_Δ) * order_pool) ∧
    Filter.Tendsto
      (fun L : ℕ =>
        ((Real.log (L : ℝ)) ^ 2 / ((L : ℝ) * Real.log (Real.log (L : ℝ)))) /
          (Real.log (L : ℝ) / (L : ℝ)))
      Filter.atTop Filter.atTop :=
  ⟨fi5_part1_asymptotic Δ_C2 c_Δ C_Δ hcΔ hCΔ hΔ_nn hΔ_anti hΔ_at_half hΔ_cutoff,
   fi5_part2_tendsto⟩

private lemma logDepthPenalty_sub_le_three {n K d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (h2d : 2 * d ≤ K) :
    logDepthPenalty n (K - d) ≤ 3 * logDepthPenalty n K := by
  unfold logDepthPenalty
  set l1 : ℕ := min n (max 1 (K - d))
  set l2 : ℕ := min n (max 1 K)
  have hl1_pos : (0 : ℝ) < (l1 : ℝ) := by
    have : 1 ≤ l1 := le_min hn (le_max_left 1 _); exact_mod_cast this
  have hl2_pos : (0 : ℝ) < (l2 : ℝ) := by
    have : 1 ≤ l2 := le_min hn (le_max_left 1 _); exact_mod_cast this
  have hl12 : l1 ≤ l2 := by
    have hsub : K - d ≤ K := Nat.sub_le K d
    exact le_min (min_le_left _ _) (le_trans (min_le_right _ _) (max_le (le_max_left _ _) (le_trans hsub (le_max_right _ _))))
  have hlog_le : Real.log (l1 : ℝ) ≤ Real.log (l2 : ℝ) :=
    Real.log_le_log hl1_pos (by exact_mod_cast hl12)
  have h3l1 : l2 ≤ 3 * l1 := by
    dsimp [l1, l2]
    have hK3 : K ≤ 3 * (K - d) := by omega
    have h1Kd : 1 ≤ K - d := by omega
    by_cases hnK : n ≤ max 1 K
    · by_cases hnKd : n ≤ max 1 (K - d)
      · omega
      · omega
    · omega
  have h3l1_real : (l2 : ℝ) ≤ 3 * (l1 : ℝ) := by exact_mod_cast h3l1
  rw [div_le_iff₀ hl1_pos]
  have hrhs_eq : 3 * ((1 + Real.log (l2 : ℝ)) / (l2 : ℝ)) * (l1 : ℝ) =
      (1 + Real.log (l2 : ℝ)) * (3 * (l1 : ℝ) / (l2 : ℝ)) := by
    field_simp [hl2_pos.ne']
  rw [hrhs_eq]
  have hratio : 1 ≤ 3 * (l1 : ℝ) / (l2 : ℝ) := by rwa [one_le_div hl2_pos]
  have hlog2_nn : 0 ≤ 1 + Real.log (l2 : ℝ) := by
    have hl2_1 : (1 : ℝ) ≤ (l2 : ℝ) := by exact_mod_cast le_min hn (le_max_left 1 K)
    linarith [Real.log_nonneg hl2_1]
  have h1 : 1 + Real.log (l1 : ℝ) ≤ 1 + Real.log (l2 : ℝ) := by linarith
  exact le_trans h1 (le_mul_of_one_le_right hlog2_nn hratio)

private lemma logDepthPenalty_ge_inv_of_lt {n K d : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) (hKd : K < 2 * d) :
    1 / (2 * (d : ℝ)) ≤ logDepthPenalty n K := by
  unfold logDepthPenalty
  set l : ℕ := min n (max 1 K)
  have hl1 : 1 ≤ l := le_min hn (le_max_left 1 K)
  have hl1_r : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
  have hl_pos : (0 : ℝ) < (l : ℝ) := by linarith
  have hl_le : l ≤ K := by dsimp [l]; exact le_trans (min_le_right _ _) (max_le hK le_rfl)
  have hl_lt2d : (l : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (by omega : l ≤ 2 * d)
  have hlog_nn : 0 ≤ Real.log (l : ℝ) := Real.log_nonneg hl1_r
  have hnum : (1 : ℝ) ≤ 1 + Real.log (l : ℝ) := by linarith only [hlog_nn]
  exact div_le_div₀ (by linarith only [hnum] : 0 ≤ 1 + Real.log (l : ℝ)) hnum hl_pos hl_lt2d

private lemma fi1_phiCap_ratio_le_fourteen
    {β z : ℝ} (hβ0 : 0 < β) (hβ_hi : β ≤ 3 / 5) (hz_lo : 11 * β / 10 ≤ z) (hz_hi : z ≤ 4 * β / 3) :
    0 ≤ z ∧ z ≤ 4 / 5 ∧ 0 < z ^ 2 - β ^ 2 ∧ 0 ≤ phiCap z ∧
      phiCap z ≤ (25 / 9 : ℝ) * β ^ 2 ∧ phiCap z / (z ^ 2 - β ^ 2) ≤ 14 := by
  have hz0 : 0 ≤ z := by linarith only [hz_lo, hβ0]
  have hz45 : z ≤ 4 / 5 := by linarith only [hz_hi, hβ_hi]
  have hz1 : z < 1 := by linarith only [hz45]
  have hden_pos : 0 < z ^ 2 - β ^ 2 := by nlinarith only [hz_lo, hβ0]
  have hpb := phiCap_and_deriv_bounds hz0 hz1
  have hphi_nn : 0 ≤ phiCap z := le_trans (div_nonneg (sq_nonneg z) (by norm_num)) hpb.2.2.1
  have hden_lo : (21 / 100 : ℝ) * β ^ 2 ≤ z ^ 2 - β ^ 2 := by nlinarith only [hz_lo, hβ0]
  have hz2_le : z ^ 2 ≤ (16 / 9 : ℝ) * β ^ 2 := by nlinarith only [hz0, hz_hi]
  have h1mz : (9 / 25 : ℝ) ≤ 1 - z ^ 2 := by
    have hz2_45 : z ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ hz0 hz45 2
    linarith only [hz2_45]
  have hdiv : z ^ 2 / (2 * (1 - z ^ 2)) ≤ ((16 / 9 : ℝ) * β ^ 2) / (2 * (9 / 25 : ℝ)) :=
    div_le_div₀ (by positivity) hz2_le (by norm_num) (by linarith only [h1mz])
  have hid : ((16 / 9 : ℝ) * β ^ 2) / (2 * (9 / 25 : ℝ)) = (200 / 81 : ℝ) * β ^ 2 := by ring
  have hphi_ub : phiCap z ≤ (25 / 9 : ℝ) * β ^ 2 := by
    linarith only [hpb.2.2.2, hdiv, hid, sq_nonneg β]
  have hratio_le : phiCap z / (z ^ 2 - β ^ 2) ≤ 14 := by
    rw [div_le_iff₀ hden_pos]
    have hid_14 : 14 * ((21 / 100 : ℝ) * β ^ 2) = (147 / 50 : ℝ) * β ^ 2 := by ring
    have h14 : (25 / 9 : ℝ) * β ^ 2 ≤ (147 / 50 : ℝ) * β ^ 2 := by linarith only [sq_nonneg β]
    have h2 : 14 * ((21 / 100 : ℝ) * β ^ 2) ≤ 14 * (z ^ 2 - β ^ 2) :=
      mul_le_mul_of_nonneg_left hden_lo (by norm_num)
    linarith only [hphi_ub, hid_14, h14, h2]
  exact ⟨hz0, hz45, hden_pos, hphi_nn, hphi_ub, hratio_le⟩

private lemma fi1_converse_part :
    ∀ (K H d n : ℕ) (ϑ f_n_K f_n_L Δ_L z lam a_K δ s r_free r_pair R_c v w
      β t _x _u χ α E_2 a_plus g_plus L_plus : ℝ),
      1 ≤ n → 0 ≤ ϑ → 0 ≤ f_n_K → f_n_K ≤ 1 →
      0 ≤ f_n_L → f_n_L ≤ 1 → f_n_K ≤ f_n_L → 0 ≤ Δ_L → 0 < δ → δ ≤ β ^ 2 →
      0 ≤ z → z ≤ 1 → 0 ≤ a_K →
      0 < β → β ≤ 3 / 5 → 0 < t → t < β → z ≤ 4 * β / 3 → 2 * t ≤ z →
      1 / 20 < χ → χ < 1 / 5 → β ≤ α →
      0 ≤ E_2 → 0 ≤ a_plus → 0 ≤ g_plus → 0 ≤ L_plus →
      s = r_free - r_pair - R_c →
      0 ≤ s →
      (1 / 2 : ℝ) * ϑ ≤ s →
      (0.00001 * β ^ 2 ≤ s → (1 / 4 : ℝ) * f_n_K ≤ s) →
      (s < 0.00001 * β ^ 2 → d ≤ K ∧ d ≤ H ∧ (1 / 4 : ℝ) * f_n_L ≤ s) →
      (1 / 2 : ℝ) * max 0 (a_K ^ 2 - z ^ 2) ≤ s →
      (E_2 / 32 + α * a_plus + χ * g_plus + L_plus / (2 * (n : ℝ)) ≤ s) →
      (|v - w| ≤ 42 * s / β ^ 2) →
      (0.001115 : ℝ) ≤ w →
      (0.00055 : ℝ) ≤ v →
      v * max 0 (z - lam) ^ 2 ≤ g_plus →
      (s < 0.00001 * β ^ 2 →
        χ * β ^ 2 * (0.99 * Δ_L - 72 * s / β ^ 2) ≤ s) →
      ∃ c_lo > 0,
        let F_n_val : ℝ := if d ≤ K ∧ d ≤ H then f_n_L + δ * Δ_L else 1 + δ
        c_lo * (ϑ + f_n_K + max 0 (z - lam) ^ 2 + max 0 (a_K ^ 2 - z ^ 2) + min δ F_n_val) ≤ s := by
  intro K H d n ϑ f_n_K f_n_L Δ_L z lam a_K δ s r_free r_pair R_c v w
    β t _x _u χ α _E_2 a_plus g_plus L_plus _hn hϑ _hfnK0 _hfnK1 _hfnL0 _hfnL1 hfn_mono hΔ0 _hδ0 hδ_ub
    _hz0 _hz1 _haK0 hβ0 _hβ_hi _ht0 _htβ _hz_ub _ht2z hχ_lo hχ_hi hαβ
    _hE2_nn ha_nn hg_nn hL_nn _hs_eq _hs_nn hs_theta hs_fnK_big hs_fnL_small
    hs_ak hs_fi2b _hvw _hw hv hrad_g hs_frame
  have hb_theta : ϑ ≤ 2 * s := by linarith only [hs_theta]
  have hb_ak : max 0 (a_K ^ 2 - z ^ 2) ≤ 2 * s := by linarith only [hs_ak]
  have hg_20 : g_plus ≤ 20 * s := by
    have h1 : (1 / 20 : ℝ) * g_plus ≤ χ * g_plus := mul_le_mul_of_nonneg_right hχ_lo.le hg_nn
    have hL_nn : 0 ≤ L_plus / (2 * (n : ℝ)) := div_nonneg hL_nn (by positivity)
    have hα_nn : 0 ≤ α * a_plus := mul_nonneg (by linarith only [hβ0, hαβ]) ha_nn
    linarith only [h1, hL_nn, hα_nn, hs_fi2b, _hE2_nn]
  have hb_rad : max 0 (z - lam) ^ 2 ≤ 40000 * s := by
    have h1 : (0.00055 : ℝ) * max 0 (z - lam) ^ 2 ≤ v * max 0 (z - lam) ^ 2 :=
      mul_le_mul_of_nonneg_right hv (sq_nonneg _)
    linarith only [h1, hrad_g, hg_20, _hs_nn]
  set F_n_val : ℝ := if d ≤ K ∧ d ≤ H then f_n_L + δ * Δ_L else 1 + δ
  have hb_fn_and_min : f_n_K + min δ F_n_val ≤ 100004 * s := by
    by_cases hs_big : 0.00001 * β ^ 2 ≤ s
    · have hfnK_le : f_n_K ≤ 4 * s := by linarith only [hs_fnK_big hs_big]
      have hmin_le : min δ F_n_val ≤ δ := min_le_left _ _
      have hδ_le : δ ≤ 100000 * s := by linarith only [hδ_ub, hs_big]
      linarith only [hfnK_le, hmin_le, hδ_le]
    · have hs_lt : s < 0.00001 * β ^ 2 := lt_of_not_ge hs_big
      obtain ⟨hdK, hdH, hfnL_le⟩ := hs_fnL_small hs_lt
      have hF_eq : F_n_val = f_n_L + δ * Δ_L := by
        have hc : d ≤ K ∧ d ≤ H := ⟨hdK, hdH⟩
        dsimp [F_n_val]
        simp [hc]
      have hmin_le : min δ F_n_val ≤ f_n_L + δ * Δ_L := by
        rw [← hF_eq]; exact min_le_right _ _
      have hfnK_le : f_n_K ≤ 4 * s := by linarith only [hfn_mono, hfnL_le]
      have hfnL_le4 : f_n_L ≤ 4 * s := by linarith only [hfnL_le]
      have hfr := hs_frame hs_lt
      have hcancel : χ * β ^ 2 * (0.99 * Δ_L - 72 * s / β ^ 2) =
          0.99 * χ * (β ^ 2 * Δ_L) - 72 * χ * s := by
        field_simp [hβ0.ne']
      rw [hcancel] at hfr
      have hcoef_lo : (0.99 / 20 : ℝ) * (β ^ 2 * Δ_L) ≤ 0.99 * χ * (β ^ 2 * Δ_L) := by
        have h1 : 0 ≤ β ^ 2 * Δ_L := mul_nonneg (sq_nonneg β) hΔ0
        nlinarith only [hχ_lo, h1]
      have hchi_s : 72 * χ * s ≤ 72 * (1 / 5) * s := by nlinarith only [hχ_hi, _hs_nn]
      have hβΔ_le : β ^ 2 * Δ_L ≤ 320 * s := by linarith only [hfr, hcoef_lo, hchi_s, _hs_nn]
      have hδΔ_le : δ * Δ_L ≤ 320 * s := by
        have h1 : δ * Δ_L ≤ β ^ 2 * Δ_L := mul_le_mul_of_nonneg_right hδ_ub hΔ0
        linarith only [h1, hβΔ_le]
      linarith only [hfnK_le, hmin_le, hfnL_le4, hδΔ_le, _hs_nn]
  refine ⟨1 / 150000, by norm_num, ?_⟩
  dsimp only
  linarith only [hb_theta, hb_ak, hb_rad, hb_fn_and_min, _hs_nn]

private lemma fi1_achievability_main
    (d : ℕ) (ϑ f_n_K f_n_L F_n_val S_free Δ_L z lam a_K δ β w u q e_star gamma C_0 barDelta : ℝ)
    (hd : 1 ≤ d) (hϑ : 0 ≤ ϑ) (hfnK_nn : 0 ≤ f_n_K) (hfnL_nn : 0 ≤ f_n_L)
    (hβ0 : 0 < β) (hβ_hi : β ≤ 3 / 5) (hz_lo : 11 * β / 10 ≤ z) (hz_hi : z ≤ 4 * β / 3)
    (hδ_lo : β ^ 2 / 4 ≤ δ) (hlamβ : β ≤ lam)
    (hu_eq : u = β ^ 2 + w * (z ^ 2 - β ^ 2)) (hC0 : 1 ≤ C_0)
    (hbar0 : 0 ≤ barDelta) (hbar_le : barDelta ≤ C_0 * Δ_L) (hbar_ub : barDelta ≤ 1 / 64)
    (hq : q ≤ e_star - gamma - 0.025)
    (hfL_le : f_n_L ≤ 3 * f_n_K) (hδΔ_le_min : δ * Δ_L ≤ min δ F_n_val)
    (hmin_nn : 0 ≤ min δ F_n_val) (hS_nn : 0 ≤ S_free)
    (hS_eq : S_free = ϑ + f_n_K + max 0 (z - lam) ^ 2 + max 0 (a_K ^ 2 - z ^ 2) + min δ F_n_val) :
    ∃ s_ach : ℝ, 0 ≤ s_ach ∧ q + 0.003 / 2 < e_star - gamma ∧
      s_ach ≤ (80000 : ℝ) * (C_0 + (d : ℝ)) * S_free := by
  obtain ⟨_hw_le, _hw_ub, _hu_match, hres_fi4⟩ :=
    fi4_free_interleaving_construction β z lam w u barDelta q e_star gamma
      hβ0 hz_lo hz_hi hlamβ hbar0 hbar_ub hq hu_eq
  obtain ⟨hz0, _hz45, hden_pos, hphi_nn, _hphi_ub, hratio_le⟩ :=
    fi1_phiCap_ratio_le_fourteen hβ0 hβ_hi hz_lo hz_hi
  set w_shift : ℝ := (z ^ 2 * barDelta + (max 0 (z - lam)) ^ 2) / (z ^ 2 - β ^ 2)
  set s_ach : ℝ := ϑ + f_n_L + w_shift * phiCap z
  have hw_shift_nn : 0 ≤ w_shift := div_nonneg (by positivity) hden_pos.le
  have hs_nn : 0 ≤ s_ach := add_nonneg (add_nonneg hϑ hfnL_nn) (mul_nonneg hw_shift_nn hphi_nn)
  refine ⟨s_ach, hs_nn, hres_fi4, ?_⟩
  have hw_phi_eq : w_shift * phiCap z =
      (z ^ 2 * barDelta + (max 0 (z - lam)) ^ 2) * (phiCap z / (z ^ 2 - β ^ 2)) := by
    dsimp [w_shift]; ring
  have hw_phi_ub : w_shift * phiCap z ≤ 14 * (z ^ 2 * barDelta + (max 0 (z - lam)) ^ 2) := by
    have hnum_nn : 0 ≤ z ^ 2 * barDelta + (max 0 (z - lam)) ^ 2 :=
      add_nonneg (mul_nonneg (sq_nonneg z) hbar0) (sq_nonneg _)
    have hm := mul_le_mul_of_nonneg_left hratio_le hnum_nn
    have hid_m : (z ^ 2 * barDelta + (max 0 (z - lam)) ^ 2) * 14 =
        14 * (z ^ 2 * barDelta + (max 0 (z - lam)) ^ 2) := by ring
    linarith only [hw_phi_eq, hm, hid_m]
  have hzΔ_ub : z ^ 2 * barDelta ≤ (8 * C_0) * (δ * Δ_L) := by
    have hz2_le : z ^ 2 ≤ 2 * β ^ 2 := by nlinarith only [hz0, hz_hi]
    have hβ2_le : β ^ 2 ≤ 4 * δ := by linarith only [hδ_lo]
    have h8δ_nn : 0 ≤ 8 * δ := by linarith only [hδ_lo, sq_nonneg β]
    have h1 : z ^ 2 * barDelta ≤ (8 * δ) * (C_0 * Δ_L) :=
      mul_le_mul (by linarith only [hz2_le, hβ2_le]) hbar_le hbar0 h8δ_nn
    have hid : (8 * δ) * (C_0 * Δ_L) = (8 * C_0) * (δ * Δ_L) := by ring
    linarith only [h1, hid]
  have hS_terms : ϑ ≤ S_free ∧ f_n_K ≤ S_free ∧ (max 0 (z - lam)) ^ 2 ≤ S_free ∧
      min δ F_n_val ≤ S_free := by
    rw [hS_eq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith only [hϑ, hfnK_nn, hmin_nn, sq_nonneg (max 0 (z - lam)), le_max_left (0 : ℝ) (a_K ^ 2 - z ^ 2)]
  have hs_ub : s_ach ≤ (112 * C_0 + 18) * S_free := by
    dsimp [s_ach]
    have h1 : 14 * (z ^ 2 * barDelta) ≤ (112 * C_0) * min δ F_n_val := by
      have h2 : (8 * C_0) * (δ * Δ_L) ≤ (8 * C_0) * min δ F_n_val :=
        mul_le_mul_of_nonneg_left hδΔ_le_min (by linarith only [hC0])
      have h3 : 14 * ((8 * C_0) * min δ F_n_val) = (112 * C_0) * min δ F_n_val := by ring
      linarith only [hzΔ_ub, h2, h3]
    have h1_S : 14 * (z ^ 2 * barDelta) ≤ (112 * C_0) * S_free :=
      le_trans h1 (mul_le_mul_of_nonneg_left hS_terms.2.2.2 (by linarith only [hC0]))
    have hsum_id : 14 * (z ^ 2 * barDelta + (max 0 (z - lam)) ^ 2) =
        14 * (z ^ 2 * barDelta) + 14 * (max 0 (z - lam)) ^ 2 := by ring
    have hrhs_id : (112 * C_0 + 18) * S_free =
        (112 * C_0) * S_free + S_free + 3 * S_free + 14 * S_free := by ring
    linarith only [hfL_le, hw_phi_ub, hsum_id, h1_S, hS_terms.1, hS_terms.2.1, hS_terms.2.2.1, hrhs_id]
  have hC_cmp : 112 * C_0 + 18 ≤ (80000 : ℝ) * (C_0 + (d : ℝ)) := by
    have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith only [hd_r, hC0]
  have hmul := mul_le_mul_of_nonneg_right hC_cmp hS_nn
  linarith only [hs_ub, hmul]

private lemma fi1_achievability_fallback
    (K H d : ℕ) (ϑ f_n_K F_n_val S_free Δ_L z lam a_K δ β q e_star gamma C_0 : ℝ)
    (hd : 1 ≤ d) (hϑ : 0 ≤ ϑ) (hfnK_nn : 0 ≤ f_n_K)
    (hβ0 : 0 < β) (hβ_hi : β ≤ 3 / 5) (hz_lo : 11 * β / 10 ≤ z) (hz_hi : z ≤ 4 * β / 3)
    (hδ_lo : β ^ 2 / 4 ≤ δ) (hδ_nn : 0 ≤ δ) (hC0 : 1 ≤ C_0)
    (hq : q ≤ e_star - gamma - 0.025)
    (hmin_nn : 0 ≤ min δ F_n_val) (hS_nn : 0 ≤ S_free)
    (hS_eq : S_free = ϑ + f_n_K + max 0 (z - lam) ^ 2 + max 0 (a_K ^ 2 - z ^ 2) + min δ F_n_val)
    (hK_inv : d ≤ K → d ≤ H → β ≤ lam → C_0 * Δ_L ≤ 1 / 64 → 1 / (2 * (d : ℝ)) ≤ f_n_K)
    (hδΔ_min : d ≤ K ∧ d ≤ H → δ * Δ_L ≤ min δ F_n_val)
    (hmin_out : ¬(d ≤ K ∧ d ≤ H) → min δ F_n_val = δ) :
    ∃ s_ach : ℝ, 0 ≤ s_ach ∧ q + 0.003 / 2 < e_star - gamma ∧
      s_ach ≤ (80000 : ℝ) * (C_0 + (d : ℝ)) * S_free := by
  have hC0_d_ge : (1 : ℝ) ≤ C_0 + (d : ℝ) := by
    have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith only [hd_r, hC0]
  have hres : q + 0.003 / 2 < e_star - gamma := by linarith only [hq]
  set s_ach : ℝ := ϑ + f_n_K + 150 * a_K ^ 2
  have hs_nn : 0 ≤ s_ach := add_nonneg (add_nonneg hϑ hfnK_nn) (mul_nonneg (by norm_num) (sq_nonneg a_K))
  refine ⟨s_ach, hs_nn, hres, ?_⟩
  have hS_terms : ϑ ≤ S_free ∧ f_n_K ≤ S_free ∧ (max 0 (z - lam)) ^ 2 ≤ S_free ∧
      max 0 (a_K ^ 2 - z ^ 2) ≤ S_free ∧ min δ F_n_val ≤ S_free := by
    rw [hS_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith only [hϑ, hfnK_nn, hmin_nn, sq_nonneg (max 0 (z - lam)), le_max_left (0 : ℝ) (a_K ^ 2 - z ^ 2)]
  have hβ2_ub : β ^ 2 ≤ (256 * C_0 + 2 * (d : ℝ)) * S_free := by
    by_cases hKH : d ≤ K ∧ d ≤ H
    · by_cases hlamβ : β ≤ lam
      · by_cases hCΔ : C_0 * Δ_L ≤ 1 / 64
        · have hinv : 1 / (2 * (d : ℝ)) ≤ f_n_K := hK_inv hKH.1 hKH.2 hlamβ hCΔ
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
          have h1_le : (1 : ℝ) ≤ 2 * (d : ℝ) * f_n_K := by
            have := mul_le_mul_of_nonneg_left hinv (by linarith only [hd_pos] : (0 : ℝ) ≤ 2 * (d : ℝ))
            rwa [mul_one_div_cancel (by linarith only [hd_pos])] at this
          have hβ2_le1 : β ^ 2 ≤ 1 := by nlinarith only [hβ0, hβ_hi]
          have hbd : β ^ 2 ≤ (2 * (d : ℝ)) * S_free := by
            have h2 : 2 * (d : ℝ) * f_n_K ≤ 2 * (d : ℝ) * S_free :=
              mul_le_mul_of_nonneg_left hS_terms.2.1 (by positivity)
            linarith only [hβ2_le1, h1_le, h2]
          have hm : (2 * (d : ℝ)) * S_free ≤ (256 * C_0 + 2 * (d : ℝ)) * S_free :=
            mul_le_mul_of_nonneg_right (by linarith only [hC0]) hS_nn
          linarith only [hbd, hm]
        · have hCΔ_gt : 1 / 64 < C_0 * Δ_L := lt_of_not_ge hCΔ
          have hδΔ_le_min : δ * Δ_L ≤ min δ F_n_val := hδΔ_min hKH
          have h1_le : 1 / (64 * C_0) ≤ Δ_L := by
            rw [div_le_iff₀ (by positivity)]
            linarith only [hCΔ_gt]
          have hmul_δ : δ * (1 / (64 * C_0)) ≤ δ * Δ_L := mul_le_mul_of_nonneg_left h1_le hδ_nn
          have hβ_le_min : β ^ 2 / (256 * C_0) ≤ min δ F_n_val := by
            have h1 : β ^ 2 / (256 * C_0) ≤ δ * (1 / (64 * C_0)) := by
              have hdiv := div_le_div_of_nonneg_right hδ_lo (by linarith only [hC0] : (0 : ℝ) ≤ 64 * C_0)
              have hid1 : β ^ 2 / 4 / (64 * C_0) = β ^ 2 / (256 * C_0) := by ring
              have hid2 : δ / (64 * C_0) = δ * (1 / (64 * C_0)) := by ring
              linarith only [hdiv, hid1, hid2]
            linarith only [h1, hmul_δ, hδΔ_le_min]
          have hβ2_C0 : β ^ 2 ≤ 256 * C_0 * min δ F_n_val := by
            have hm := mul_le_mul_of_nonneg_left hβ_le_min (by linarith only [hC0] : (0 : ℝ) ≤ 256 * C_0)
            have hid : 256 * C_0 * (β ^ 2 / (256 * C_0)) = β ^ 2 :=
              mul_div_cancel₀ _ (by linarith only [hC0] : (256 : ℝ) * C_0 ≠ 0)
            linarith only [hm, hid]
          have hbd : β ^ 2 ≤ (256 * C_0) * S_free := by
            have hm := mul_le_mul_of_nonneg_left hS_terms.2.2.2.2 (by linarith only [hC0] : (0 : ℝ) ≤ 256 * C_0)
            linarith only [hβ2_C0, hm]
          have hd_nn : 0 ≤ 2 * (d : ℝ) * S_free := mul_nonneg (by positivity) hS_nn
          have hid_bd : (256 * C_0 + 2 * (d : ℝ)) * S_free =
              (256 * C_0) * S_free + 2 * (d : ℝ) * S_free := by ring
          linarith only [hbd, hd_nn, hid_bd]
      · have hlam_lt : lam < β := lt_of_not_ge hlamβ
        have hsub_ge : β / 10 ≤ z - lam := by linarith only [hz_lo, hlam_lt]
        have hsq_ge : (β / 10) ^ 2 ≤ (max 0 (z - lam)) ^ 2 := by
          have hm := pow_le_pow_left₀ (by linarith only [hβ0]) hsub_ge 2
          have hm2 : z - lam ≤ max 0 (z - lam) := le_max_right _ _
          have hm3 := pow_le_pow_left₀ (by linarith only [hβ0, hsub_ge]) hm2 2
          linarith only [hm, hm3]
        have hβ2_100 : β ^ 2 ≤ 100 * S_free := by linarith only [hsq_ge, hS_terms.2.2.1]
        have hcmp : 100 ≤ 256 * C_0 + 2 * (d : ℝ) := by linarith only [hC0_d_ge, hC0]
        have hm := mul_le_mul_of_nonneg_right hcmp hS_nn
        linarith only [hβ2_100, hm]
    · have hmin_eq : min δ F_n_val = δ := hmin_out hKH
      have hβ2_4 : β ^ 2 ≤ 4 * S_free := by linarith only [hmin_eq, hδ_lo, hS_terms.2.2.2.2]
      have hcmp : 4 ≤ 256 * C_0 + 2 * (d : ℝ) := by linarith only [hC0_d_ge, hC0]
      have hm := mul_le_mul_of_nonneg_right hcmp hS_nn
      linarith only [hβ2_4, hm]
  have hz2_ub : z ^ 2 ≤ (16 / 9 : ℝ) * β ^ 2 := by nlinarith only [hz_lo, hβ0, hz_hi]
  have haK2_ub : a_K ^ 2 ≤ z ^ 2 + max 0 (a_K ^ 2 - z ^ 2) := by
    linarith only [le_max_right (0 : ℝ) (a_K ^ 2 - z ^ 2)]
  have haK_S : 150 * a_K ^ 2 ≤ (79000 : ℝ) * (C_0 + (d : ℝ)) * S_free := by
    have h1 : a_K ^ 2 ≤ (16 / 9 : ℝ) * ((256 * C_0 + 2 * (d : ℝ)) * S_free) + S_free := by
      linarith only [haK2_ub, hz2_ub, hβ2_ub, hS_terms.2.2.2.1]
    have h2 : 150 * ((16 / 9 : ℝ) * (256 * C_0 + 2 * (d : ℝ)) + 1) ≤ (79000 : ℝ) * (C_0 + (d : ℝ)) := by
      have hid_2 : (79000 : ℝ) * (C_0 + (d : ℝ)) -
          150 * ((16 / 9 : ℝ) * (256 * C_0 + 2 * (d : ℝ)) + 1) =
          (32200 / 3 : ℝ) * C_0 + (235400 / 3 : ℝ) * (d : ℝ) - 150 := by ring
      have h150 : 150 ≤ (32200 / 3 : ℝ) * C_0 + (235400 / 3 : ℝ) * (d : ℝ) := by
        have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith only [hC0, hd_r]
      linarith only [hid_2, h150]
    have h3 := mul_le_mul_of_nonneg_right h2 hS_nn
    have hid_lhs : 150 * ((16 / 9 : ℝ) * ((256 * C_0 + 2 * (d : ℝ)) * S_free) + S_free) =
        150 * ((16 / 9 : ℝ) * (256 * C_0 + 2 * (d : ℝ)) + 1) * S_free := by ring
    linarith only [h1, h3, hid_lhs]
  have hϑf_S : ϑ + f_n_K ≤ 2 * ((C_0 + (d : ℝ)) * S_free) := by
    have h1 : 2 ≤ 2 * (C_0 + (d : ℝ)) := by linarith only [hC0_d_ge]
    have h2 := mul_le_mul_of_nonneg_right h1 hS_nn
    have hid : (2 * (C_0 + (d : ℝ))) * S_free = 2 * ((C_0 + (d : ℝ)) * S_free) := by ring
    linarith only [hS_terms.1, hS_terms.2.1, h2, hid]
  have haK_S' : 150 * a_K ^ 2 ≤ (79000 : ℝ) * ((C_0 + (d : ℝ)) * S_free) := by
    have hid : (79000 : ℝ) * (C_0 + (d : ℝ)) * S_free = (79000 : ℝ) * ((C_0 + (d : ℝ)) * S_free) := by ring
    linarith only [haK_S, hid]
  have htot_id : (79000 : ℝ) * ((C_0 + (d : ℝ)) * S_free) + 2 * ((C_0 + (d : ℝ)) * S_free) ≤
      (80000 : ℝ) * (C_0 + (d : ℝ)) * S_free := by
    have hid8 : (80000 : ℝ) * (C_0 + (d : ℝ)) * S_free =
        (80000 : ℝ) * ((C_0 + (d : ℝ)) * S_free) := by ring
    have hsum_nn : 0 ≤ (C_0 + (d : ℝ)) * S_free := mul_nonneg (by linarith only [hC0_d_ge]) hS_nn
    linarith only [hid8, hsum_nn]
  dsimp [s_ach]
  linarith only [haK_S', hϑf_S, htot_id]

/-- **FI1**: Full positive-reserve free-interleaving feasibility order:
`r*_free(λ) - r_pair - R_c ≍ ϑ + f_n(K) + (z - λ)_+^2 + (a_K^2 - z^2)_+ + min{δ, F_n^δ(K, H)}`.
Combines the enlarged-history variance charge (`FI2b`), near-uniqueness panel cut (`FI2c`),
bank-simulator `AR1K` cutoff, pilot-prefix Jensen bound, and matching construction (`FI3`, `FI4`). -/
theorem fi1_free_interleaving_positive_reserve :
    (∀ (K H d n : ℕ) (ϑ f_n_K f_n_L Δ_L z lam a_K δ s r_free r_pair R_c v w
      β t _x _u χ α E_2 a_plus g_plus L_plus : ℝ),
      1 ≤ n → 0 ≤ ϑ → 0 ≤ f_n_K → f_n_K ≤ 1 →
      0 ≤ f_n_L → f_n_L ≤ 1 → f_n_K ≤ f_n_L → 0 ≤ Δ_L → 0 < δ → δ ≤ β ^ 2 →
      0 ≤ z → z ≤ 1 → 0 ≤ a_K →
      0 < β → β ≤ 3 / 5 → 0 < t → t < β → z ≤ 4 * β / 3 → 2 * t ≤ z →
      1 / 20 < χ → χ < 1 / 5 → β ≤ α →
      0 ≤ E_2 → 0 ≤ a_plus → 0 ≤ g_plus → 0 ≤ L_plus →
      s = r_free - r_pair - R_c →
      0 ≤ s →
      (1 / 2 : ℝ) * ϑ ≤ s →
      (0.00001 * β ^ 2 ≤ s → (1 / 4 : ℝ) * f_n_K ≤ s) →
      (s < 0.00001 * β ^ 2 → d ≤ K ∧ d ≤ H ∧ (1 / 4 : ℝ) * f_n_L ≤ s) →
      (1 / 2 : ℝ) * max 0 (a_K ^ 2 - z ^ 2) ≤ s →
      (E_2 / 32 + α * a_plus + χ * g_plus + L_plus / (2 * (n : ℝ)) ≤ s) →
      (|v - w| ≤ 42 * s / β ^ 2) →
      (0.001115 : ℝ) ≤ w →
      (0.00055 : ℝ) ≤ v →
      v * max 0 (z - lam) ^ 2 ≤ g_plus →
      (s < 0.00001 * β ^ 2 →
        χ * β ^ 2 * (0.99 * Δ_L - 72 * s / β ^ 2) ≤ s) →
      ∃ c_lo > 0,
        let F_n_val : ℝ := if d ≤ K ∧ d ≤ H then f_n_L + δ * Δ_L else 1 + δ
        c_lo * (ϑ + f_n_K + max 0 (z - lam) ^ 2 + max 0 (a_K ^ 2 - z ^ 2) + min δ F_n_val) ≤ s) ∧
    (∀ (K H d n : ℕ) (ϑ Δ_L z lam a_K δ β w u q e_star gamma C_0 barDelta : ℝ),
      1 ≤ n → 1 ≤ K → 1 ≤ d → 0 ≤ ϑ →
      0 ≤ Δ_L → Δ_L ≤ 1 →
      0 < β → β ≤ 3 / 5 →
      11 * β / 10 ≤ z → z ≤ 4 * β / 3 →
      β ^ 2 / 4 ≤ δ → δ ≤ β ^ 2 →
      0 ≤ a_K → 0 ≤ lam → 0 ≤ w → w ≤ 1 →
      u = β ^ 2 + w * (z ^ 2 - β ^ 2) →
      1 ≤ C_0 → 0 ≤ barDelta →
      (d ≤ K → d ≤ H → barDelta ≤ C_0 * Δ_L) →
      q ≤ e_star - gamma - 0.025 →
      let f_n_K : ℝ := logDepthPenalty n K
      let f_n_L : ℝ := logDepthPenalty n (K - d)
      let F_n_val : ℝ := if d ≤ K ∧ d ≤ H then f_n_L + δ * Δ_L else 1 + δ
      let S_free : ℝ := ϑ + f_n_K + max 0 (z - lam) ^ 2 + max 0 (a_K ^ 2 - z ^ 2) + min δ F_n_val
      ∃ s_ach : ℝ, 0 ≤ s_ach ∧
        q + 0.003 / 2 < e_star - gamma ∧
        s_ach ≤ (80000 : ℝ) * (C_0 + (d : ℝ)) * S_free) := by
  refine ⟨fi1_converse_part, ?_⟩
  intro K H d n ϑ Δ_L z lam a_K δ β w u q e_star gamma C_0 barDelta
    hn hK hd hϑ hΔ0 hΔ1 hβ0 hβ_hi hz_lo hz_hi hδ_lo _hδ_ub _haK _hlam _hw0 _hw1
    hu_eq hC0 hbar0 hbar_bd hq f_n_K f_n_L F_n_val S_free
  have hfnK_nn : 0 ≤ f_n_K := (logDepthPenalty_pos hn K).le
  have hfnL_nn : 0 ≤ f_n_L := (logDepthPenalty_pos hn (K - d)).le
  have hδ_nn : 0 ≤ δ := le_trans (div_nonneg (sq_nonneg β) (by norm_num)) hδ_lo
  have hF_nn : 0 ≤ F_n_val := by
    dsimp [F_n_val]
    split_ifs
    · exact add_nonneg hfnL_nn (mul_nonneg hδ_nn hΔ0)
    · linarith only [hδ_nn]
  have hmin_nn : 0 ≤ min δ F_n_val := le_min hδ_nn hF_nn
  have hS_nn : 0 ≤ S_free :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg hϑ hfnK_nn) (sq_nonneg _)) (le_max_left _ _)) hmin_nn
  by_cases hmain : d ≤ K ∧ d ≤ H ∧ β ≤ lam ∧ C_0 * Δ_L ≤ 1 / 64 ∧ 2 * d ≤ K
  · rcases hmain with ⟨hdK, hdH, hlamβ, hCΔ, h2d⟩
    have hfL_le : f_n_L ≤ 3 * f_n_K := logDepthPenalty_sub_le_three hn hd h2d
    have hδΔ_le_min : δ * Δ_L ≤ min δ F_n_val := by
      have hF_eq : F_n_val = f_n_L + δ * Δ_L := by
        have hc : d ≤ K ∧ d ≤ H := ⟨hdK, hdH⟩
        dsimp [F_n_val]
        simp [hc]
      rw [hF_eq]
      exact le_min (mul_le_of_le_one_right hδ_nn hΔ1) (le_add_of_nonneg_left hfnL_nn)
    exact fi1_achievability_main d ϑ f_n_K f_n_L F_n_val S_free Δ_L z lam a_K δ β w u q e_star gamma C_0 barDelta
      hd hϑ hfnK_nn hfnL_nn hβ0 hβ_hi hz_lo hz_hi hδ_lo hlamβ hu_eq hC0 hbar0
      (hbar_bd hdK hdH) (le_trans (hbar_bd hdK hdH) hCΔ) hq hfL_le hδΔ_le_min hmin_nn hS_nn rfl
  · have hK_inv : d ≤ K → d ≤ H → β ≤ lam → C_0 * Δ_L ≤ 1 / 64 → 1 / (2 * (d : ℝ)) ≤ f_n_K := by
      intro hdK hdH hlamβ hCΔ
      have hK_lt : K < 2 * d := by
        by_contra hge
        exact hmain ⟨hdK, hdH, hlamβ, hCΔ, le_of_not_gt hge⟩
      exact logDepthPenalty_ge_inv_of_lt hn hK hK_lt
    have hδΔ_min : d ≤ K ∧ d ≤ H → δ * Δ_L ≤ min δ F_n_val := by
      intro hKH
      have hF_eq : F_n_val = f_n_L + δ * Δ_L := by
        dsimp [F_n_val]
        simp [hKH]
      rw [hF_eq]
      exact le_min (mul_le_of_le_one_right hδ_nn hΔ1) (le_add_of_nonneg_left hfnL_nn)
    have hmin_out : ¬(d ≤ K ∧ d ≤ H) → min δ F_n_val = δ := by
      intro hKH
      have hF_eq : F_n_val = 1 + δ := by
        dsimp [F_n_val]
        simp [hKH]
      rw [hF_eq]
      exact min_eq_left (by linarith only [hδ_nn])
    exact fi1_achievability_fallback K H d ϑ f_n_K F_n_val S_free Δ_L z lam a_K δ β q e_star gamma C_0
      hd hϑ hfnK_nn hβ0 hβ_hi hz_lo hz_hi hδ_lo hδ_nn hC0 hq hmin_nn hS_nn rfl
      hK_inv hδΔ_min hmin_out

end FullRangeAndFreeInterleaving
end UMT1.Ch09
