module

public import UMT1.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Max
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Chapter 10: Tangent Quartic Law & All-Deployment-Reserve Transition (`UMT1.Ch10`)

Formalization of `UMT_ACCEPTANCE_MATRIX.md` §6d (`QC1`–`QC5`), §6e (`QC4a`), and §6h (`ZR1`–`ZR5`).

All theorems depend strictly on Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`
or `[]`), with zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, and
zero linter warnings under `weak.linter.mathlibStandardSet = true`.
-/

@[expose] public section

namespace UMT1.Ch10

open UMT1
open scoped BigOperators

/-! ## Section 1: Analytic Enclosures, Tangent Contact & Quartic Setup (`QC1`–`QC2a`, `QC4a`) -/

section TangentContactAndQuartic

/-- Weighted Cauchy-Schwarz on a finite probability space. -/
lemma finDist_cs {Ω : Type*} [Fintype Ω] (dist : FinDist Ω) (x y : Ω → ℝ) :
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

lemma phiCap_zero : phiCap 0 = 0 := by
  unfold phiCap binEnt
  norm_num
  rw [one_div, Real.log_inv]
  ring

lemma phiCapDeriv_zero : phiCapDeriv 0 = 0 := by
  unfold phiCapDeriv
  norm_num

lemma hasDerivAt_phiCapDeriv_open {x : ℝ} (hx_lo : -1 < x) (hx_hi : x < 1) :
    HasDerivAt phiCapDeriv (phiCapSecondDeriv x) x := by
  have h1px : 0 < 1 + x := by linarith
  have h1mx : 0 < 1 - x := by linarith
  have hnum : HasDerivAt (fun t : ℝ => 1 + t) 1 x :=
    (hasDerivAt_id' x).const_add (1 : ℝ)
  have hden : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    simpa using (hasDerivAt_id' x).const_sub (1 : ℝ)
  have hlog1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
    simpa [one_div] using (hnum.log h1px.ne')
  have hlog2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((-1) / (1 - x)) x := by
    simpa [div_eq_mul_inv] using (hden.log h1mx.ne')
  have hcomb : HasDerivAt (fun t : ℝ => (Real.log (1 + t) - Real.log (1 - t)) / 2)
      ((1 / (1 + x) - (-1) / (1 - x)) / 2) x :=
    (hlog1.fun_sub hlog2).div_const 2
  have h1mx2 : 1 - x ^ 2 ≠ 0 := by nlinarith
  have hval : (1 / (1 + x) - (-1) / (1 - x)) / 2 = phiCapSecondDeriv x := by
    unfold phiCapSecondDeriv
    field_simp [h1px.ne', h1mx.ne', h1mx2]
    ring
  rw [hval] at hcomb
  have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds x := isOpen_Ioo.mem_nhds ⟨hx_lo, hx_hi⟩
  refine hcomb.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hmem (fun t ht => ?_))
  have ht1 : 0 < 1 + t := by linarith [ht.1]
  have ht2 : 0 < 1 - t := by linarith [ht.2]
  unfold phiCapDeriv
  rw [Real.log_div ht1.ne' ht2.ne']
  ring

private lemma hasDerivAt_sub_sq (z x : ℝ) :
    HasDerivAt (fun t : ℝ => (t - z) ^ 2) (2 * (x - z)) x := by
  have hd := ((hasDerivAt_id' x).sub_const z).fun_pow 2
  exact hd.congr_deriv (by norm_num)

private lemma hasDerivAt_linear_sub (c z x : ℝ) :
    HasDerivAt (fun t : ℝ => c * (t - z)) c x := by
  have hd := ((hasDerivAt_id' x).sub_const z).const_mul c
  exact hd.congr_deriv (by ring)

private lemma hasDerivAt_div_one_sub_sq (y : ℝ) (hy : 1 - y ^ 2 ≠ 0) :
    HasDerivAt (fun t : ℝ => t / (1 - t ^ 2)) ((1 + y ^ 2) / (1 - y ^ 2) ^ 2) y := by
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y :=
    ((hasDerivAt_id' y).fun_pow 2).congr_deriv (by norm_num)
  have hden : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * y) y :=
    (hsq.const_sub (1 : ℝ)).congr_deriv (by ring)
  have hdiv := (hasDerivAt_id' y).fun_div hden hy
  exact hdiv.congr_deriv (by field_simp [hy]; ring)

private lemma hasDerivAt_sq_div_two_one_sub_sq (y : ℝ) (hy : 1 - y ^ 2 ≠ 0) :
    HasDerivAt (fun t : ℝ => t ^ 2 / (2 * (1 - t ^ 2))) (y / (1 - y ^ 2) ^ 2) y := by
  have hnum : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y :=
    ((hasDerivAt_id' y).fun_pow 2).congr_deriv (by norm_num)
  have hden : HasDerivAt (fun t : ℝ => 2 * (1 - t ^ 2)) (-4 * y) y :=
    ((hnum.const_sub (1 : ℝ)).const_mul 2).congr_deriv (by ring)
  have hdiv := hnum.fun_div hden (mul_ne_zero two_ne_zero hy)
  exact hdiv.congr_deriv (by field_simp [hy]; ring)

lemma phiCapDeriv_monoOn : MonotoneOn phiCapDeriv (Set.Ico 0 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
    (f' := phiCapSecondDeriv) ?_ ?_ ?_
  · intro y hy
    exact (hasDerivAt_phiCapDeriv_open (by linarith [hy.1]) hy.2).continuousAt.continuousWithinAt
  · intro y hy
    have hy' : y ∈ Set.Ioo 0 1 := by simpa [interior_Ico] using hy
    exact (hasDerivAt_phiCapDeriv_open (by linarith [hy'.1]) hy'.2).hasDerivWithinAt
  · intro y hy
    have hy' : y ∈ Set.Ioo 0 1 := by simpa [interior_Ico] using hy
    have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy'.1, hy'.2]
    unfold phiCapSecondDeriv
    positivity

/-- Curvature bounds on `phiCapDeriv` and `phiCap` for `0 ≤ v < 1`. -/
lemma phiCap_curv_bounds {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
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
        exact ((hasDerivAt_phiCapDeriv_open (by linarith [hy.1])
          (by linarith [hy.2, hv1])).fun_sub (hasDerivAt_id' y)).continuousAt.continuousWithinAt
      · intro y hy
        have hy' : y ∈ Set.Ioo 0 v := by simpa [interior_Icc] using hy
        exact ((hasDerivAt_phiCapDeriv_open (by linarith [hy'.1])
          (by linarith [hy'.2, hv1])).fun_sub (hasDerivAt_id' y)).hasDerivWithinAt
      · intro y hy
        have hy' : y ∈ Set.Ioo 0 v := by simpa [interior_Icc] using hy
        have hy_lt : y < 1 := lt_trans hy'.2 hv1
        have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy'.1, hy_lt]
        unfold phiCapSecondDeriv
        have hsub : 1 / (1 - y ^ 2) - 1 = y ^ 2 / (1 - y ^ 2) := by
          field_simp [hpos.ne']; ring
        rw [hsub]
        positivity
    have hf0 : f 0 = 0 := by dsimp [f]; rw [phiCapDeriv_zero]; ring
    have hle := hf_mono ⟨le_rfl, hv0⟩ ⟨hv0, le_rfl⟩ hv0
    rw [hf0] at hle
    dsimp [f] at hle
    linarith
  have hderiv_hi : phiCapDeriv v ≤ v / (1 - v ^ 2) := by
    let g : ℝ → ℝ := fun y => y / (1 - y ^ 2) - phiCapDeriv y
    have hg_mono : MonotoneOn g (Set.Icc 0 v) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 v)
        (f' := fun y => (1 + y ^ 2) / (1 - y ^ 2) ^ 2 - phiCapSecondDeriv y) ?_ ?_ ?_
      · intro y hy
        have hy_lt : y < 1 := lt_of_le_of_lt hy.2 hv1
        have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy_lt]
        have hq := hasDerivAt_div_one_sub_sq y hpos.ne'
        exact (hq.fun_sub (hasDerivAt_phiCapDeriv_open (by linarith [hy.1]) hy_lt)).continuousAt.continuousWithinAt
      · intro y hy
        have hy' : y ∈ Set.Ioo 0 v := by simpa [interior_Icc] using hy
        have hy_lt : y < 1 := lt_trans hy'.2 hv1
        have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy'.1, hy_lt]
        have hq := hasDerivAt_div_one_sub_sq y hpos.ne'
        exact (hq.fun_sub (hasDerivAt_phiCapDeriv_open (by linarith [hy'.1]) hy_lt)).hasDerivWithinAt
      · intro y hy
        have hy' : y ∈ Set.Ioo 0 v := by simpa [interior_Icc] using hy
        have hy_lt : y < 1 := lt_trans hy'.2 hv1
        have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy'.1, hy_lt]
        unfold phiCapSecondDeriv
        have hsub : (1 + y ^ 2) / (1 - y ^ 2) ^ 2 - 1 / (1 - y ^ 2) =
            2 * y ^ 2 / (1 - y ^ 2) ^ 2 := by
          field_simp [hpos.ne']; ring
        rw [hsub]
        positivity
    have hg0 : g 0 = 0 := by dsimp [g]; rw [phiCapDeriv_zero]; ring
    have hle := hg_mono ⟨le_rfl, hv0⟩ ⟨hv0, le_rfl⟩ hv0
    rw [hg0] at hle
    dsimp [g] at hle
    linarith
  have hphi_lo : v ^ 2 / 2 ≤ phiCap v := phiCap_ge_sq_div_two (by linarith) hv1.le
  have hphi_hi : phiCap v ≤ v ^ 2 / (2 * (1 - v ^ 2)) := by
    let p : ℝ → ℝ := fun y => y ^ 2 / (2 * (1 - y ^ 2)) - phiCap y
    have hp_mono : MonotoneOn p (Set.Icc 0 v) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 v)
        (f' := fun y => y / (1 - y ^ 2) ^ 2 - phiCapDeriv y) ?_ ?_ ?_
      · intro y hy
        have hy_lt : y < 1 := lt_of_le_of_lt hy.2 hv1
        have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy_lt]
        have hq := hasDerivAt_sq_div_two_one_sub_sq y hpos.ne'
        exact (hq.fun_sub (hasDerivAt_phiCap (by linarith [hy.1]) hy_lt)).continuousAt.continuousWithinAt
      · intro y hy
        have hy' : y ∈ Set.Ioo 0 v := by simpa [interior_Icc] using hy
        have hy_lt : y < 1 := lt_trans hy'.2 hv1
        have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy'.1, hy_lt]
        have hq := hasDerivAt_sq_div_two_one_sub_sq y hpos.ne'
        exact (hq.fun_sub (hasDerivAt_phiCap (by linarith [hy'.1]) hy_lt)).hasDerivWithinAt
      · intro y hy
        have hy' : y ∈ Set.Ioo 0 v := by simpa [interior_Icc] using hy
        have hy_lt : y < 1 := lt_trans hy'.2 hv1
        have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy'.1, hy_lt]
        have hderiv_y : phiCapDeriv y ≤ y / (1 - y ^ 2) := by
          let g2 : ℝ → ℝ := fun t => t / (1 - t ^ 2) - phiCapDeriv t
          have hg2_mono : MonotoneOn g2 (Set.Icc 0 y) := by
            refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 y)
              (f' := fun t => (1 + t ^ 2) / (1 - t ^ 2) ^ 2 - phiCapSecondDeriv t) ?_ ?_ ?_
            · intro t ht
              have ht_lt : t < 1 := lt_of_le_of_lt ht.2 hy_lt
              have htpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht_lt]
              have hq := hasDerivAt_div_one_sub_sq t htpos.ne'
              exact (hq.fun_sub (hasDerivAt_phiCapDeriv_open (by linarith [ht.1]) ht_lt)).continuousAt.continuousWithinAt
            · intro t ht
              have ht' : t ∈ Set.Ioo 0 y := by simpa [interior_Icc] using ht
              have ht_lt : t < 1 := lt_trans ht'.2 hy_lt
              have htpos : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht_lt]
              have hq := hasDerivAt_div_one_sub_sq t htpos.ne'
              exact (hq.fun_sub (hasDerivAt_phiCapDeriv_open (by linarith [ht'.1]) ht_lt)).hasDerivWithinAt
            · intro t ht
              have ht' : t ∈ Set.Ioo 0 y := by simpa [interior_Icc] using ht
              have ht_lt : t < 1 := lt_trans ht'.2 hy_lt
              have htpos : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht_lt]
              unfold phiCapSecondDeriv
              have hsub : (1 + t ^ 2) / (1 - t ^ 2) ^ 2 - 1 / (1 - t ^ 2) =
                  2 * t ^ 2 / (1 - t ^ 2) ^ 2 := by
                field_simp [htpos.ne']; ring
              rw [hsub]
              positivity
          have hg20 : g2 0 = 0 := by dsimp [g2]; rw [phiCapDeriv_zero]; ring
          have hle2 := hg2_mono ⟨le_rfl, hy'.1.le⟩ ⟨hy'.1.le, le_rfl⟩ hy'.1.le
          rw [hg20] at hle2
          dsimp [g2] at hle2
          linarith
        have hstep : y / (1 - y ^ 2) ≤ y / (1 - y ^ 2) ^ 2 := by
          have hsq : (1 - y ^ 2) ^ 2 ≤ 1 - y ^ 2 := by nlinarith [sq_nonneg y, hy'.1, hy_lt]
          exact div_le_div_of_nonneg_left hy'.1.le (sq_pos_of_pos hpos) hsq
        linarith
    have hp0 : p 0 = 0 := by dsimp [p]; rw [phiCap_zero]; ring
    have hle := hp_mono ⟨le_rfl, hv0⟩ ⟨hv0, le_rfl⟩ hv0
    rw [hp0] at hle
    dsimp [p] at hle
    linarith
  exact ⟨hderiv_lo, hderiv_hi, hphi_lo, hphi_hi⟩

/-- Second-order Taylor remainder bracket for `phiCap` on `0 ≤ z ≤ m < 1`:
`(Φ''(z)/2)(m - z)^2 ≤ Φ(m) - Φ(z) - Φ'(z)(m - z) ≤ (Φ''(m)/2)(m - z)^2`. -/
lemma phiCap_second_order_bracket {z m : ℝ} (hz0 : 0 ≤ z) (hzm : z ≤ m) (hm1 : m < 1) :
    (phiCapSecondDeriv z / 2) * (m - z) ^ 2 ≤
      phiCap m - phiCap z - phiCapDeriv z * (m - z) ∧
    phiCap m - phiCap z - phiCapDeriv z * (m - z) ≤
      (phiCapSecondDeriv m / 2) * (m - z) ^ 2 := by
  have hz1 : z < 1 := lt_of_le_of_lt hzm hm1
  have hlow : (phiCapSecondDeriv z / 2) * (m - z) ^ 2 ≤
      phiCap m - phiCap z - phiCapDeriv z * (m - z) := by
    let f : ℝ → ℝ := fun x =>
      phiCap x - phiCap z - phiCapDeriv z * (x - z) - (phiCapSecondDeriv z / 2) * (x - z) ^ 2
    have hf_mono : MonotoneOn f (Set.Icc z m) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc z m)
        (f' := fun x => phiCapDeriv x - phiCapDeriv z - phiCapSecondDeriv z * (x - z)) ?_ ?_ ?_
      · intro x hx
        have hx_lo : -1 < x := by linarith [hx.1]
        have hx_lt : x < 1 := lt_of_le_of_lt hx.2 hm1
        have hd1 : HasDerivAt (fun t => phiCap t - phiCap z - phiCapDeriv z * (t - z))
            (phiCapDeriv x - phiCapDeriv z) x :=
          (((hasDerivAt_phiCap hx_lo hx_lt).sub_const (phiCap z)).sub
            (hasDerivAt_linear_sub (phiCapDeriv z) z x)).congr_deriv (by ring)
        have hd3 : HasDerivAt (fun t => (phiCapSecondDeriv z / 2) * (t - z) ^ 2)
            (phiCapSecondDeriv z * (x - z)) x :=
          ((hasDerivAt_sub_sq z x).const_mul (phiCapSecondDeriv z / 2)).congr_deriv (by ring)
        exact (hd1.fun_sub hd3).continuousAt.continuousWithinAt
      · intro x hx
        have hx' : x ∈ Set.Ioo z m := by simpa [interior_Icc] using hx
        have hx_lo : -1 < x := by linarith [hx'.1]
        have hx_lt : x < 1 := lt_trans hx'.2 hm1
        have hd1 : HasDerivAt (fun t => phiCap t - phiCap z - phiCapDeriv z * (t - z))
            (phiCapDeriv x - phiCapDeriv z) x :=
          (((hasDerivAt_phiCap hx_lo hx_lt).sub_const (phiCap z)).sub
            (hasDerivAt_linear_sub (phiCapDeriv z) z x)).congr_deriv (by ring)
        have hd3 : HasDerivAt (fun t => (phiCapSecondDeriv z / 2) * (t - z) ^ 2)
            (phiCapSecondDeriv z * (x - z)) x :=
          ((hasDerivAt_sub_sq z x).const_mul (phiCapSecondDeriv z / 2)).congr_deriv (by ring)
        exact (hd1.fun_sub hd3).hasDerivWithinAt
      · intro x hx
        have hx' : x ∈ Set.Ioo z m := by simpa [interior_Icc] using hx
        have hx_lt : x < 1 := lt_trans hx'.2 hm1
        let g : ℝ → ℝ := fun t => phiCapDeriv t - phiCapDeriv z - phiCapSecondDeriv z * (t - z)
        have hg_mono : MonotoneOn g (Set.Icc z x) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc z x)
            (f' := fun t => phiCapSecondDeriv t - phiCapSecondDeriv z) ?_ ?_ ?_
          · intro t ht
            have ht_lt : t < 1 := lt_of_le_of_lt ht.2 hx_lt
            have hd1 := (hasDerivAt_phiCapDeriv_open (by linarith [ht.1]) ht_lt).sub_const (phiCapDeriv z)
            have hd2 := hasDerivAt_linear_sub (phiCapSecondDeriv z) z t
            exact (hd1.fun_sub hd2).continuousAt.continuousWithinAt
          · intro t ht
            have ht' : t ∈ Set.Ioo z x := by simpa [interior_Icc] using ht
            have ht_lt : t < 1 := lt_trans ht'.2 hx_lt
            have hd1 := (hasDerivAt_phiCapDeriv_open (by linarith [ht'.1]) ht_lt).sub_const (phiCapDeriv z)
            have hd2 := hasDerivAt_linear_sub (phiCapSecondDeriv z) z t
            exact (hd1.fun_sub hd2).hasDerivWithinAt
          · intro t ht
            have ht' : t ∈ Set.Ioo z x := by simpa [interior_Icc] using ht
            have ht_lt : t < 1 := lt_trans ht'.2 hx_lt
            unfold phiCapSecondDeriv
            have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht_lt]
            have hle : 1 - t ^ 2 ≤ 1 - z ^ 2 := by nlinarith [ht'.1]
            have hdiv : 1 / (1 - z ^ 2) ≤ 1 / (1 - t ^ 2) :=
              div_le_div_of_nonneg_left zero_le_one h1 hle
            linarith
        have hg_z : g z = 0 := by dsimp [g]; ring
        have hle := hg_mono ⟨le_rfl, hx'.1.le⟩ ⟨hx'.1.le, le_rfl⟩ hx'.1.le
        rw [hg_z] at hle
        dsimp [g] at hle
        linarith
    have hfz : f z = 0 := by dsimp [f]; ring
    have hle := hf_mono ⟨le_rfl, hzm⟩ ⟨hzm, le_rfl⟩ hzm
    rw [hfz] at hle
    dsimp [f] at hle
    linarith
  have hup : phiCap m - phiCap z - phiCapDeriv z * (m - z) ≤
      (phiCapSecondDeriv m / 2) * (m - z) ^ 2 := by
    let f : ℝ → ℝ := fun x =>
      (phiCapSecondDeriv m / 2) * (x - z) ^ 2 - (phiCap x - phiCap z - phiCapDeriv z * (x - z))
    have hf_mono : MonotoneOn f (Set.Icc z m) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc z m)
        (f' := fun x => phiCapSecondDeriv m * (x - z) - (phiCapDeriv x - phiCapDeriv z)) ?_ ?_ ?_
      · intro x hx
        have hx_lo : -1 < x := by linarith [hx.1]
        have hx_lt : x < 1 := lt_of_le_of_lt hx.2 hm1
        have hd3 : HasDerivAt (fun t => (phiCapSecondDeriv m / 2) * (t - z) ^ 2)
            (phiCapSecondDeriv m * (x - z)) x :=
          ((hasDerivAt_sub_sq z x).const_mul (phiCapSecondDeriv m / 2)).congr_deriv (by ring)
        have hd1 : HasDerivAt (fun t => phiCap t - phiCap z - phiCapDeriv z * (t - z))
            (phiCapDeriv x - phiCapDeriv z) x :=
          (((hasDerivAt_phiCap hx_lo hx_lt).sub_const (phiCap z)).sub
            (hasDerivAt_linear_sub (phiCapDeriv z) z x)).congr_deriv (by ring)
        exact (hd3.fun_sub hd1).continuousAt.continuousWithinAt
      · intro x hx
        have hx' : x ∈ Set.Ioo z m := by simpa [interior_Icc] using hx
        have hx_lo : -1 < x := by linarith [hx'.1]
        have hx_lt : x < 1 := lt_trans hx'.2 hm1
        have hd3 : HasDerivAt (fun t => (phiCapSecondDeriv m / 2) * (t - z) ^ 2)
            (phiCapSecondDeriv m * (x - z)) x :=
          ((hasDerivAt_sub_sq z x).const_mul (phiCapSecondDeriv m / 2)).congr_deriv (by ring)
        have hd1 : HasDerivAt (fun t => phiCap t - phiCap z - phiCapDeriv z * (t - z))
            (phiCapDeriv x - phiCapDeriv z) x :=
          (((hasDerivAt_phiCap hx_lo hx_lt).sub_const (phiCap z)).sub
            (hasDerivAt_linear_sub (phiCapDeriv z) z x)).congr_deriv (by ring)
        exact (hd3.fun_sub hd1).hasDerivWithinAt
      · intro x hx
        have hx' : x ∈ Set.Ioo z m := by simpa [interior_Icc] using hx
        have hx_lt : x < 1 := lt_trans hx'.2 hm1
        let g : ℝ → ℝ := fun t => phiCapSecondDeriv m * (t - z) - (phiCapDeriv t - phiCapDeriv z)
        have hg_mono : MonotoneOn g (Set.Icc z x) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc z x)
            (f' := fun t => phiCapSecondDeriv m - phiCapSecondDeriv t) ?_ ?_ ?_
          · intro t ht
            have ht_lt : t < 1 := lt_of_le_of_lt ht.2 hx_lt
            have hd2 := hasDerivAt_linear_sub (phiCapSecondDeriv m) z t
            have hd1 := (hasDerivAt_phiCapDeriv_open (by linarith [ht.1]) ht_lt).sub_const (phiCapDeriv z)
            exact (hd2.fun_sub hd1).continuousAt.continuousWithinAt
          · intro t ht
            have ht' : t ∈ Set.Ioo z x := by simpa [interior_Icc] using ht
            have ht_lt : t < 1 := lt_trans ht'.2 hx_lt
            have hd2 := hasDerivAt_linear_sub (phiCapSecondDeriv m) z t
            have hd1 := (hasDerivAt_phiCapDeriv_open (by linarith [ht'.1]) ht_lt).sub_const (phiCapDeriv z)
            exact (hd2.fun_sub hd1).hasDerivWithinAt
          · intro t ht
            have ht' : t ∈ Set.Ioo z x := by simpa [interior_Icc] using ht
            have ht_lt : t < 1 := lt_trans ht'.2 hx_lt
            unfold phiCapSecondDeriv
            have h1 : 0 < 1 - m ^ 2 := by nlinarith [hm1, hz0, hzm]
            have htm2 : t ^ 2 ≤ m ^ 2 := by nlinarith [ht'.1, ht'.2, hx'.2, hz0]
            have hle : 1 - m ^ 2 ≤ 1 - t ^ 2 := by linarith
            have hdiv : 1 / (1 - t ^ 2) ≤ 1 / (1 - m ^ 2) :=
              div_le_div_of_nonneg_left zero_le_one h1 hle
            linarith
        have hg_z : g z = 0 := by dsimp [g]; ring
        have hle := hg_mono ⟨le_rfl, hx'.1.le⟩ ⟨hx'.1.le, le_rfl⟩ hx'.1.le
        rw [hg_z] at hle
        dsimp [g] at hle
        linarith
    have hfz : f z = 0 := by dsimp [f]; ring
    have hle := hf_mono ⟨le_rfl, hzm⟩ ⟨hzm, le_rfl⟩ hzm
    rw [hfz] at hle
    dsimp [f] at hle
    linarith
  exact ⟨hlow, hup⟩

/-- Convex secant upper bound: `Φ(m) - Φ(z) ≤ Φ'(m) (m - z)` for `0 ≤ z ≤ m < 1`. -/
lemma phiCap_sub_le_deriv_mul {z m : ℝ} (hz0 : 0 ≤ z) (hzm : z ≤ m) (hm1 : m < 1) :
    phiCap m - phiCap z ≤ phiCapDeriv m * (m - z) := by
  let f : ℝ → ℝ := fun y => phiCapDeriv m * (m - y) - (phiCap m - phiCap y)
  have hf_anti : AntitoneOn f (Set.Icc z m) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc z m)
      (f' := fun y => phiCapDeriv y - phiCapDeriv m) ?_ ?_ ?_
    · intro y hy
      have hy_lt : y < 1 := lt_of_le_of_lt hy.2 hm1
      have hd1 : HasDerivAt (fun t => phiCapDeriv m * (m - t)) (-phiCapDeriv m) y :=
        (((hasDerivAt_id' y).const_sub m).const_mul (phiCapDeriv m)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun t => phiCap m - phiCap t) (-phiCapDeriv y) y :=
        ((hasDerivAt_phiCap (by linarith [hy.1]) hy_lt).const_sub (phiCap m)).congr_deriv (by ring)
      exact (hd1.fun_sub hd2).continuousAt.continuousWithinAt
    · intro y hy
      have hy' : y ∈ Set.Ioo z m := by simpa [interior_Icc] using hy
      have hy_lt : y < 1 := lt_trans hy'.2 hm1
      have hd1 : HasDerivAt (fun t => phiCapDeriv m * (m - t)) (-phiCapDeriv m) y :=
        (((hasDerivAt_id' y).const_sub m).const_mul (phiCapDeriv m)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun t => phiCap m - phiCap t) (-phiCapDeriv y) y :=
        ((hasDerivAt_phiCap (by linarith [hy'.1]) hy_lt).const_sub (phiCap m)).congr_deriv (by ring)
      exact ((hd1.fun_sub hd2).congr_deriv (by ring)).hasDerivWithinAt
    · intro y hy
      have hy' : y ∈ Set.Ioo z m := by simpa [interior_Icc] using hy
      have hy_lt : y < 1 := lt_trans hy'.2 hm1
      have hderiv := phiCapDeriv_monoOn ⟨by linarith [hy'.1], hy_lt⟩ ⟨by linarith, hm1⟩ hy'.2.le
      linarith
  have hfm : f m = 0 := by dsimp [f]; ring
  have hle := hf_anti ⟨le_rfl, hzm⟩ ⟨hzm, le_rfl⟩ hzm
  rw [hfm] at hle
  dsimp [f] at hle
  linarith

noncomputable def qcW : ℝ := 1 / 1024

/-- Tangent slope parameter `A = (z^2 - β^2) / (z - t)`. -/
noncomputable def qcSlopeA (β t z : ℝ) : ℝ := (z ^ 2 - β ^ 2) / (z - t)

/-- Tangent contact gap `D_* = 2 z - A = ((z - t)^2 + β^2 - t^2) / (z - t)`. -/
noncomputable def qcDStar (β t z : ℝ) : ℝ := ((z - t) ^ 2 + β ^ 2 - t ^ 2) / (z - t)

/-- Independent pilot gain function `H(b) = E[clippedQuadGain λ (b * V_P)]`. -/
noncomputable def qcPilotGain {Ω : Type*} [Fintype Ω] (dist : FinDist Ω)
    (lam : ℝ) (V_P : Ω → ℝ) (b : ℝ) : ℝ :=
  ∑ ω : Ω, dist.prob ω * clippedQuadGain lam (b * V_P ω)

/-- Derivative of `qcPilotGain`: `H'(b) = 2 E[V_P * min (b * V_P) λ]` for `b ≥ 0`. -/
noncomputable def qcPilotGainDeriv {Ω : Type*} [Fintype Ω] (dist : FinDist Ω)
    (lam : ℝ) (V_P : Ω → ℝ) (b : ℝ) : ℝ :=
  ∑ ω : Ω, dist.prob ω * (2 * V_P ω * min (b * V_P ω) lam)

private lemma qcD_anti_step {x y : ℝ} (hx0 : 0 < x - 2 / 5) (hy0 : 0 < y - 2 / 5)
    (hxy : x ≤ y) (hprod : (x - 2 / 5) * (y - 2 / 5) ≤ 1 / 5) :
    qcDStar (3 / 5) (2 / 5) y ≤ qcDStar (3 / 5) (2 / 5) x := by
  unfold qcDStar
  have hid : ((x - 2 / 5) ^ 2 + (3 / 5 : ℝ) ^ 2 - (2 / 5) ^ 2) / (x - 2 / 5) -
      ((y - 2 / 5) ^ 2 + (3 / 5 : ℝ) ^ 2 - (2 / 5) ^ 2) / (y - 2 / 5) =
      (y - x) * ((1 / 5 : ℝ) - (x - 2 / 5) * (y - 2 / 5)) / ((x - 2 / 5) * (y - 2 / 5)) := by
    have hxne : x - 2 / 5 ≠ 0 := hx0.ne'
    have hyne : y - 2 / 5 ≠ 0 := hy0.ne'
    have hxyne : (x - 2 / 5) * (y - 2 / 5) ≠ 0 := mul_ne_zero hxne hyne
    rw [div_sub_div _ _ hxne hyne, div_eq_div_iff hxyne hxyne]
    ring
  have hnum_nn : 0 ≤ (y - x) * ((1 / 5 : ℝ) - (x - 2 / 5) * (y - 2 / 5)) :=
    mul_nonneg (by linarith) (by linarith)
  have hdiff_nn : 0 ≤ ((x - 2 / 5) ^ 2 + (3 / 5 : ℝ) ^ 2 - (2 / 5) ^ 2) / (x - 2 / 5) -
      ((y - 2 / 5) ^ 2 + (3 / 5 : ℝ) ^ 2 - (2 / 5) ^ 2) / (y - 2 / 5) := by
    rw [hid]; exact div_nonneg hnum_nn (mul_pos hx0 hy0).le
  linarith

private lemma qc1_p_lo :
    (1 : ℝ) < (1 + (0.7165587030739625 : ℝ)) ^ 7 * (1 - 0.7165587030739625) ^ 3 := by
  norm_num

private lemma qc1_p_hi :
    (1 + (0.7165587030739626 : ℝ)) ^ 7 * (1 - 0.7165587030739626) ^ 3 < 1 := by
  norm_num

private lemma qc1_num_cl_lo :
    (0.001115856038 : ℝ) <
      qcW * phiCapSecondDeriv 0.7165587030739625 /
        (2 * (qcDStar (3 / 5) (2 / 5) 0.7165587030739625) ^ 2) := by
  unfold qcW phiCapSecondDeriv qcDStar; norm_num

private lemma qc1_num_cl_hi :
    qcW * phiCapSecondDeriv 0.7165587030739626 /
      (2 * (qcDStar (3 / 5) (2 / 5) 0.7165587030739626) ^ 2) < (0.001115856039 : ℝ) := by
  unfold qcW phiCapSecondDeriv qcDStar; norm_num

private lemma qc1_num_cg_lo :
    (151.766032593999 : ℝ) <
      ((3 / 5 : ℝ) ^ 2 + qcW * ((0.7165587030739625 : ℝ) ^ 2 - (3 / 5) ^ 2)) ^ 2 *
        phiCapSecondDeriv 0.7165587030739625 /
          (2 * qcW * (qcDStar (3 / 5) (2 / 5) 0.7165587030739625) ^ 2) := by
  unfold qcW phiCapSecondDeriv qcDStar; norm_num

private lemma qc1_num_cg_hi :
    ((3 / 5 : ℝ) ^ 2 + qcW * ((0.7165587030739626 : ℝ) ^ 2 - (3 / 5) ^ 2)) ^ 2 *
      phiCapSecondDeriv 0.7165587030739626 /
        (2 * qcW * (qcDStar (3 / 5) (2 / 5) 0.7165587030739626) ^ 2) <
      (151.766032594000 : ℝ) := by
  unfold qcW phiCapSecondDeriv qcDStar; norm_num

private lemma qc1_part1_exists :
    ∀ β t : ℝ, ((β = 3 / 5 ∧ t = 2 / 5) ∨ (0 < β ∧ β ≤ 1 / 10 ∧ t = 3 * β / 5)) →
      ∃ z ∈ Set.Ioo (11 * β / 10) (4 * β / 3),
        (z - t) * phiCapDeriv z = phiCap z := by
  intro β t hreg
  rcases hreg with ⟨rfl, rfl⟩ | ⟨hβ0, hβ1, rfl⟩
  · let P : ℝ → ℝ := fun z => (1 + z) ^ 7 * (1 - z) ^ 3
    have hP_cont : ContinuousOn P (Set.Icc (0.7165587030739625 : ℝ) 0.7165587030739626) :=
      ((continuous_const.add continuous_id).pow 7 |>.mul
        ((continuous_const.sub continuous_id).pow 3)).continuousOn
    have hP_lo : (1 : ℝ) < P 0.7165587030739625 := qc1_p_lo
    have hP_hi : P 0.7165587030739626 < 1 := qc1_p_hi
    have hmem : (1 : ℝ) ∈ Set.Icc (P 0.7165587030739626) (P 0.7165587030739625) :=
      ⟨hP_hi.le, hP_lo.le⟩
    obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc' (by norm_num) hP_cont hmem
    have hz_ne_lo : z ≠ 0.7165587030739625 := by intro h; subst h; linarith
    have hz_ne_hi : z ≠ 0.7165587030739626 := by intro h; subst h; linarith
    have hz_oo : z ∈ Set.Ioo (11 * (3 / 5 : ℝ) / 10) (4 * (3 / 5 : ℝ) / 3) :=
      ⟨by linarith [lt_of_le_of_ne hz_mem.1 hz_ne_lo.symm],
       by linarith [lt_of_le_of_ne hz_mem.2 hz_ne_hi]⟩
    have htan := (tanRoot_two_fifths_poly_equiv (by linarith [hz_oo.1]) (by linarith [hz_oo.2])).mpr hz_eq
    exact ⟨z, hz_oo, htan⟩
  · let F : ℝ → ℝ := fun z => (z - 3 * β / 5) * phiCapDeriv z - phiCap z
    set z₁ : ℝ := 11 * β / 10
    set z₂ : ℝ := 4 * β / 3
    have hz₁_z₂ : z₁ ≤ z₂ := by dsimp [z₁, z₂]; linarith
    have hz₁0 : 0 ≤ z₁ := by dsimp [z₁]; linarith
    have hz₂1 : z₂ < 1 := by dsimp [z₂]; linarith
    have hF_cont : ContinuousOn F (Set.Icc z₁ z₂) := by
      intro y hy
      have hy_lo : -1 < y := by dsimp [z₁] at hy; linarith [hy.1]
      have hy_lt : y < 1 := lt_of_le_of_lt hy.2 hz₂1
      have hcd := (hasDerivAt_phiCapDeriv_open hy_lo hy_lt).continuousAt
      have hcp := (hasDerivAt_phiCap hy_lo hy_lt).continuousAt
      exact (((continuousAt_id.sub continuousAt_const).mul hcd).sub hcp).continuousWithinAt
    have hc1 := phiCap_curv_bounds hz₁0 (lt_of_le_of_lt hz₁_z₂ hz₂1)
    have hF1 : F z₁ < 0 := by
      dsimp [F]
      have h_den : (0.9879 : ℝ) ≤ 1 - z₁ ^ 2 := by dsimp [z₁]; nlinarith
      have hderiv_le : phiCapDeriv z₁ ≤ z₁ / 0.9879 :=
        le_trans hc1.2.1 (div_le_div_of_nonneg_left hz₁0 (by norm_num) h_den)
      have hmul : (z₁ - 3 * β / 5) * phiCapDeriv z₁ ≤ (z₁ - 3 * β / 5) * (z₁ / 0.9879) :=
        mul_le_mul_of_nonneg_left hderiv_le (by dsimp [z₁]; linarith)
      have hneg : (z₁ - 3 * β / 5) * (z₁ / 0.9879) - z₁ ^ 2 / 2 < 0 := by
        have heq : (z₁ - 3 * β / 5) * (z₁ / 0.9879) - z₁ ^ 2 / 2 =
            (11 / 20 / 0.9879 - 121 / 200) * β ^ 2 := by dsimp [z₁]; ring
        rw [heq]
        exact mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hβ0)
      linarith [hc1.2.2.1]
    have hc2 := phiCap_curv_bounds (by dsimp [z₂]; linarith) hz₂1
    have hF2 : 0 < F z₂ := by
      dsimp [F]
      have h_den : (221 / 225 : ℝ) ≤ 1 - z₂ ^ 2 := by dsimp [z₂]; nlinarith
      have hphi_le : phiCap z₂ ≤ z₂ ^ 2 / (2 * (221 / 225)) :=
        le_trans hc2.2.2.2 (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith [h_den]))
      have hmul : (z₂ - 3 * β / 5) * z₂ ≤ (z₂ - 3 * β / 5) * phiCapDeriv z₂ :=
        mul_le_mul_of_nonneg_left hc2.1 (by dsimp [z₂]; linarith)
      have hpos : 0 < (z₂ - 3 * β / 5) * z₂ - z₂ ^ 2 / (2 * (221 / 225)) := by
        have heq : (z₂ - 3 * β / 5) * z₂ - z₂ ^ 2 / (2 * (221 / 225)) =
            (44 / 45 - 16 / 9 / (2 * (221 / 225))) * β ^ 2 := by dsimp [z₂]; ring
        rw [heq]
        exact mul_pos (by norm_num) (sq_pos_of_pos hβ0)
      linarith
    obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc hz₁_z₂ hF_cont ⟨hF1.le, hF2.le⟩
    have hne1 : z ≠ z₁ := by intro h; subst h; linarith
    have hne2 : z ≠ z₂ := by intro h; subst h; linarith
    exact ⟨z, ⟨lt_of_le_of_ne hz_mem.1 hne1.symm, lt_of_le_of_ne hz_mem.2 hne2⟩,
      by dsimp [F] at hz_eq; linarith⟩

private lemma qc1_part2_uniform :
    ∀ β t z : ℝ,
      ((β = 3 / 5 ∧ t = 2 / 5) ∨ (0 < β ∧ β ≤ 1 / 10 ∧ t = 3 * β / 5)) →
      z ∈ Set.Ioo (11 * β / 10) (4 * β / 3) →
      13 * β / 30 ≤ z - t ∧
      qcDStar β t z = 2 * z - qcSlopeA β t z ∧
      7 * β / 5 < qcDStar β t z ∧ qcDStar β t z ≤ 2 * β ∧
      qcW * phiCap z ≤ (z ^ 2 - β ^ 2) / 2 := by
  intro β t z hreg hz
  have hβ0 : 0 < β := by rcases hreg with ⟨rfl, _⟩ | ⟨h, _⟩ <;> linarith
  have hzt_pos : 0 < z - t := by rcases hreg with ⟨rfl, rfl⟩ | ⟨_, _, rfl⟩ <;> linarith [hz.1]
  have hzt_13 : 13 * β / 30 ≤ z - t := by rcases hreg with ⟨rfl, rfl⟩ | ⟨_, _, rfl⟩ <;> linarith [hz.1]
  have hD_eq : qcDStar β t z = 2 * z - qcSlopeA β t z := by
    unfold qcDStar qcSlopeA
    field_simp [hzt_pos.ne']; ring
  have hD_pos : 0 < qcDStar β t z := by
    unfold qcDStar
    have hnum : 0 < (z - t) ^ 2 + β ^ 2 - t ^ 2 := by
      rcases hreg with ⟨rfl, rfl⟩ | ⟨_, _, rfl⟩ <;> nlinarith
    exact div_pos hnum hzt_pos
  have hD_gt : 7 * β / 5 < qcDStar β t z := by
    have hsq : (7 * β / 5) ^ 2 < (qcDStar β t z) ^ 2 := by
      have hbt : 49 * β ^ 2 / 25 < 4 * (β ^ 2 - t ^ 2) := by
        rcases hreg with ⟨rfl, rfl⟩ | ⟨_, _, rfl⟩ <;> nlinarith [sq_pos_of_pos hβ0]
      have hamgm : 4 * (β ^ 2 - t ^ 2) ≤ (qcDStar β t z) ^ 2 := by
        unfold qcDStar
        rw [div_pow, le_div_iff₀ (sq_pos_of_pos hzt_pos)]
        have h1 : 0 ≤ ((z - t) ^ 2 - (β ^ 2 - t ^ 2)) ^ 2 := sq_nonneg _
        linarith
      linarith
    nlinarith [hD_pos]
  have hD_le : qcDStar β t z ≤ 2 * β := by
    unfold qcDStar
    rw [div_le_iff₀ hzt_pos]
    have hlo : β - t ≤ z - t := by rcases hreg with ⟨rfl, rfl⟩ | ⟨_, _, rfl⟩ <;> linarith [hz.1]
    have hhi : z - t ≤ β + t := by rcases hreg with ⟨rfl, rfl⟩ | ⟨_, _, rfl⟩ <;> linarith [hz.2]
    have hprod : 0 ≤ ((z - t) - (β - t)) * ((β + t) - (z - t)) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hR0_le : qcW * phiCap z ≤ (z ^ 2 - β ^ 2) / 2 := by
    have hz0 : 0 ≤ z := by linarith [hz.1]
    have hz1 : z < 4 / 5 := by rcases hreg with ⟨rfl, _⟩ | ⟨_, h, _⟩ <;> linarith [hz.2]
    have hc := phiCap_curv_bounds hz0 (by linarith)
    have hphi_ub : phiCap z ≤ z ^ 2 / (2 * (1 - (4 / 5) ^ 2)) := by
      have h1 : 2 * (1 - (4 / 5 : ℝ) ^ 2) ≤ 2 * (1 - z ^ 2) := by nlinarith
      exact le_trans hc.2.2.2 (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) h1)
    have hzw : qcW * (z ^ 2 / (2 * (1 - (4 / 5) ^ 2))) ≤ (z ^ 2 - β ^ 2) / 2 := by
      have hval : (1 / 1024 : ℝ) * (z ^ 2 / (2 * (1 - (4 / 5 : ℝ) ^ 2))) = (25 / 18432 : ℝ) * z ^ 2 := by ring
      have hzb : (121 / 100 : ℝ) * β ^ 2 ≤ z ^ 2 := by nlinarith [hz.1]
      have hzw' : (1 / 1024 : ℝ) * (z ^ 2 / (2 * (1 - (4 / 5 : ℝ) ^ 2))) ≤ (z ^ 2 - β ^ 2) / 2 := by
        linarith [hval, hzb]
      simpa [qcW] using hzw'
    have hw0 : (0 : ℝ) ≤ qcW := by unfold qcW; norm_num
    linarith [mul_le_mul_of_nonneg_left hphi_ub hw0, hzw]
  exact ⟨hzt_13, hD_eq, hD_gt, hD_le, hR0_le⟩

private lemma qc1_part3_cert :
    ∀ z : ℝ, z ∈ Set.Ioo (0.66 : ℝ) 0.80 → (z - 2 / 5) * phiCapDeriv z = phiCap z →
      let u := (3 / 5 : ℝ) ^ 2 + qcW * (z ^ 2 - (3 / 5) ^ 2)
      let D := qcDStar (3 / 5) (2 / 5) z
      let C_lam := qcW * phiCapSecondDeriv z / (2 * D ^ 2)
      let C_g := u ^ 2 * phiCapSecondDeriv z / (2 * qcW * D ^ 2)
      0.716558703073 < z ∧ z < 0.716558703074 ∧
      0.001115856038 < C_lam ∧ C_lam < 0.001115856039 ∧
      151.766032593999 < C_g ∧ C_g < 151.766032594000 := by
  intro z hz htan u D C_lam C_g
  have hz_poly : (1 + z) ^ 7 * (1 - z) ^ 3 = 1 :=
    (tanRoot_two_fifths_poly_equiv (by linarith [hz.1]) (by linarith [hz.2])).mp htan
  set z_lo : ℝ := 0.7165587030739625
  set z_hi : ℝ := 0.7165587030739626
  have hP_anti : StrictAntiOn (fun y : ℝ => (1 + y) ^ 7 * (1 - y) ^ 3) (Set.Icc 0.66 0.80) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0.66 0.80) ?_ ?_
    · exact ((continuous_const.add continuous_id).pow 7 |>.mul
        ((continuous_const.sub continuous_id).pow 3)).continuousOn
    · intro y hy
      have hy' : y ∈ Set.Ioo (0.66 : ℝ) 0.80 := by simpa [interior_Icc] using hy
      have hd1 : HasDerivAt (fun t : ℝ => (1 + t) ^ 7) (7 * (1 + y) ^ 6) y :=
        (((hasDerivAt_id' y).const_add (1 : ℝ)).fun_pow 7).congr_deriv (by norm_num)
      have hd2 : HasDerivAt (fun t : ℝ => (1 - t) ^ 3) (-3 * (1 - y) ^ 2) y :=
        (((hasDerivAt_id' y).const_sub (1 : ℝ)).fun_pow 3).congr_deriv (by ring)
      have hderiv : HasDerivAt (fun t : ℝ => (1 + t) ^ 7 * (1 - t) ^ 3)
          ((4 - 10 * y) * (1 + y) ^ 6 * (1 - y) ^ 2) y :=
        (hd1.fun_mul hd2).congr_deriv (by ring)
      rw [hderiv.deriv]
      have h1 : 4 - 10 * y < 0 := by linarith [hy'.1]
      have h2 : 0 < (1 + y) ^ 6 := pow_pos (by linarith [hy'.1]) 6
      have h3 : 0 < (1 - y) ^ 2 := pow_pos (by linarith [hy'.2]) 2
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h1 h2) h3
  have hP_lo : 1 < (1 + z_lo) ^ 7 * (1 - z_lo) ^ 3 := qc1_p_lo
  have hP_hi : (1 + z_hi) ^ 7 * (1 - z_hi) ^ 3 < 1 := qc1_p_hi
  have hz_lo_ge066 : (0.66 : ℝ) ≤ z_lo := by dsimp [z_lo]; norm_num
  have hz_lo_le080 : z_lo ≤ (0.80 : ℝ) := by dsimp [z_lo]; norm_num
  have hz_hi_ge066 : (0.66 : ℝ) ≤ z_hi := by dsimp [z_hi]; norm_num
  have hz_hi_le080 : z_hi ≤ (0.80 : ℝ) := by dsimp [z_hi]; norm_num
  have hz_gt : z_lo < z := by
    by_contra hle
    have h1 : z ≤ z_lo := le_of_not_gt hle
    have h2 := hP_anti.antitoneOn ⟨hz.1.le, hz.2.le⟩ ⟨hz_lo_ge066, hz_lo_le080⟩ h1
    linarith
  have hz_lt : z < z_hi := by
    by_contra hle
    have h1 : z_hi ≤ z := le_of_not_gt hle
    have h2 := hP_anti.antitoneOn ⟨hz_hi_ge066, hz_hi_le080⟩ ⟨hz.1.le, hz.2.le⟩ h1
    linarith
  have hz12_lo : 0.716558703073 < z :=
    lt_of_le_of_lt (by dsimp [z_lo]; norm_num) hz_gt
  have hz12_hi : z < 0.716558703074 :=
    lt_of_lt_of_le hz_lt (by dsimp [z_hi]; norm_num)
  have hz_lo_pos : 0 ≤ z_lo := by dsimp [z_lo]; norm_num
  have hz_sq_lo : z_lo ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hz_lo_pos hz_gt.le 2
  have hz_sq_hi : z ^ 2 ≤ z_hi ^ 2 := pow_le_pow_left₀ (by linarith [hz.1]) hz_lt.le 2
  have hw_pos : (0 : ℝ) < qcW := by unfold qcW; norm_num
  have hw0 : (0 : ℝ) ≤ qcW := hw_pos.le
  have hu_lo : (3 / 5 : ℝ) ^ 2 + qcW * (z_lo ^ 2 - (3 / 5) ^ 2) ≤ u := by
    dsimp [u]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right hz_sq_lo ((3 / 5 : ℝ) ^ 2)) hw0)
  have hu_hi : u ≤ (3 / 5 : ℝ) ^ 2 + qcW * (z_hi ^ 2 - (3 / 5) ^ 2) := by
    dsimp [u]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right hz_sq_hi ((3 / 5 : ℝ) ^ 2)) hw0)
  have hz_sq_lt : z ^ 2 < 0.64 := by nlinarith [hz.1, hz.2]
  have h1mz_pos : 0 < 1 - z ^ 2 := by linarith
  have h1mz_hi_pos : 0 < 1 - z_hi ^ 2 := by dsimp [z_hi]; norm_num
  have hphi2_lo : phiCapSecondDeriv z_lo ≤ phiCapSecondDeriv z := by
    unfold phiCapSecondDeriv
    exact div_le_div_of_nonneg_left zero_le_one h1mz_pos (by linarith [hz_sq_lo])
  have hphi2_hi : phiCapSecondDeriv z ≤ phiCapSecondDeriv z_hi := by
    unfold phiCapSecondDeriv
    exact div_le_div_of_nonneg_left zero_le_one h1mz_hi_pos (by linarith [hz_sq_hi])
  have hD_lo : qcDStar (3 / 5) (2 / 5) z_hi ≤ D := by
    dsimp [D]
    have hx0 : 0 < z - 2 / 5 := by linarith [hz.1]
    have hy0 : 0 < z_hi - 2 / 5 := by dsimp [z_hi]; norm_num
    have hprod : (z - 2 / 5) * (z_hi - 2 / 5) ≤ 1 / 5 := by
      have h1 : z - 2 / 5 ≤ 0.32 := by linarith
      have h2 : z_hi - 2 / 5 ≤ 0.32 := by dsimp [z_hi]; norm_num
      nlinarith [hx0, hy0]
    exact qcD_anti_step hx0 hy0 hz_lt.le hprod
  have hD_hi : D ≤ qcDStar (3 / 5) (2 / 5) z_lo := by
    dsimp [D]
    have hx0 : 0 < z_lo - 2 / 5 := by dsimp [z_lo]; norm_num
    have hy0 : 0 < z - 2 / 5 := by linarith [hz.1]
    have hprod : (z_lo - 2 / 5) * (z - 2 / 5) ≤ 1 / 5 := by
      have h1 : z_lo - 2 / 5 ≤ 0.32 := by dsimp [z_lo]; norm_num
      have h2 : z - 2 / 5 ≤ 0.32 := by linarith
      nlinarith [hx0, hy0]
    exact qcD_anti_step hx0 hy0 hz_gt.le hprod
  have hD_hi_pos : 0 < qcDStar (3 / 5) (2 / 5) z_hi := by unfold qcDStar; dsimp [z_hi]; norm_num
  have hD_pos : 0 < D := lt_of_lt_of_le hD_hi_pos hD_lo
  have hp2_nn : 0 ≤ phiCapSecondDeriv z := by
    unfold phiCapSecondDeriv; exact div_nonneg zero_le_one h1mz_pos.le
  have hp2_hi_nn : 0 ≤ phiCapSecondDeriv z_hi := by
    unfold phiCapSecondDeriv; exact div_nonneg zero_le_one h1mz_hi_pos.le
  have hCl_lo : qcW * phiCapSecondDeriv z_lo / (2 * (qcDStar (3 / 5) (2 / 5) z_lo) ^ 2) ≤ C_lam := by
    dsimp [C_lam]
    have hnum : qcW * phiCapSecondDeriv z_lo ≤ qcW * phiCapSecondDeriv z :=
      mul_le_mul_of_nonneg_left hphi2_lo hw0
    have hden : 2 * D ^ 2 ≤ 2 * (qcDStar (3 / 5) (2 / 5) z_lo) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD_pos.le hD_hi 2) (by norm_num)
    exact div_le_div₀ (mul_nonneg hw0 hp2_nn) hnum (mul_pos two_pos (sq_pos_of_pos hD_pos)) hden
  have hCl_hi : C_lam ≤ qcW * phiCapSecondDeriv z_hi / (2 * (qcDStar (3 / 5) (2 / 5) z_hi) ^ 2) := by
    dsimp [C_lam]
    have hnum : qcW * phiCapSecondDeriv z ≤ qcW * phiCapSecondDeriv z_hi :=
      mul_le_mul_of_nonneg_left hphi2_hi hw0
    have hden : 2 * (qcDStar (3 / 5) (2 / 5) z_hi) ^ 2 ≤ 2 * D ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD_hi_pos.le hD_lo 2) (by norm_num)
    exact div_le_div₀ (mul_nonneg hw0 hp2_hi_nn) hnum (mul_pos two_pos (sq_pos_of_pos hD_hi_pos)) hden
  have hu_lo_pos : 0 ≤ (3 / 5 : ℝ) ^ 2 + qcW * (z_lo ^ 2 - (3 / 5) ^ 2) := by
    unfold qcW; dsimp [z_lo]; norm_num
  have hCg_lo : ((3 / 5 : ℝ) ^ 2 + qcW * (z_lo ^ 2 - (3 / 5) ^ 2)) ^ 2 * phiCapSecondDeriv z_lo /
      (2 * qcW * (qcDStar (3 / 5) (2 / 5) z_lo) ^ 2) ≤ C_g := by
    dsimp [C_g]
    have hnum : ((3 / 5 : ℝ) ^ 2 + qcW * (z_lo ^ 2 - (3 / 5) ^ 2)) ^ 2 * phiCapSecondDeriv z_lo ≤
        u ^ 2 * phiCapSecondDeriv z := by
      have hsq : ((3 / 5 : ℝ) ^ 2 + qcW * (z_lo ^ 2 - (3 / 5) ^ 2)) ^ 2 ≤ u ^ 2 :=
        pow_le_pow_left₀ hu_lo_pos hu_lo 2
      have hp2_lo_nn : 0 ≤ phiCapSecondDeriv z_lo := by
        unfold phiCapSecondDeriv; dsimp [z_lo]; norm_num
      exact mul_le_mul hsq hphi2_lo hp2_lo_nn (sq_nonneg u)
    have hden : 2 * qcW * D ^ 2 ≤ 2 * qcW * (qcDStar (3 / 5) (2 / 5) z_lo) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD_pos.le hD_hi 2) (mul_nonneg (by norm_num) hw0)
    exact div_le_div₀ (mul_nonneg (sq_nonneg u) hp2_nn) hnum
      (mul_pos (mul_pos two_pos hw_pos) (sq_pos_of_pos hD_pos)) hden
  have hCg_hi : C_g ≤ ((3 / 5 : ℝ) ^ 2 + qcW * (z_hi ^ 2 - (3 / 5) ^ 2)) ^ 2 * phiCapSecondDeriv z_hi /
      (2 * qcW * (qcDStar (3 / 5) (2 / 5) z_hi) ^ 2) := by
    dsimp [C_g]
    have hnum : u ^ 2 * phiCapSecondDeriv z ≤
        ((3 / 5 : ℝ) ^ 2 + qcW * (z_hi ^ 2 - (3 / 5) ^ 2)) ^ 2 * phiCapSecondDeriv z_hi := by
      have hsq : u ^ 2 ≤ ((3 / 5 : ℝ) ^ 2 + qcW * (z_hi ^ 2 - (3 / 5) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (le_trans hu_lo_pos hu_lo) hu_hi 2
      exact mul_le_mul hsq hphi2_hi hp2_nn (sq_nonneg _)
    have hden : 2 * qcW * (qcDStar (3 / 5) (2 / 5) z_hi) ^ 2 ≤ 2 * qcW * D ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD_hi_pos.le hD_lo 2) (mul_nonneg (by norm_num) hw0)
    exact div_le_div₀ (mul_nonneg (sq_nonneg _) hp2_hi_nn) hnum
      (mul_pos (mul_pos two_pos hw_pos) (sq_pos_of_pos hD_hi_pos)) hden
  exact ⟨hz12_lo, hz12_hi, lt_of_lt_of_le qc1_num_cl_lo hCl_lo, lt_of_le_of_lt hCl_hi qc1_num_cl_hi,
    lt_of_lt_of_le qc1_num_cg_lo hCg_lo, lt_of_le_of_lt hCg_hi qc1_num_cg_hi⟩

/-- **QC1**: Tangent contact setup for both `(3/5, 2/5)` and vanishing-`β` (`t = 3β/5`) regimes:
existence of root `z ∈ (11β/10, 4β/3)` satisfying `(z - t) Φ'(z) = Φ(z)`, uniform slope
bounds `7β/5 < D_* ≤ 2β`, `R_0 ≤ (z^2 - β^2)/2`, and certified 12-digit enclosures at `(3/5, 2/5)`. -/
theorem qc1_tangent_contact_setup :
    (∀ β t : ℝ, ((β = 3 / 5 ∧ t = 2 / 5) ∨ (0 < β ∧ β ≤ 1 / 10 ∧ t = 3 * β / 5)) →
      ∃ z ∈ Set.Ioo (11 * β / 10) (4 * β / 3),
        (z - t) * phiCapDeriv z = phiCap z) ∧
    (∀ β t z : ℝ,
      ((β = 3 / 5 ∧ t = 2 / 5) ∨ (0 < β ∧ β ≤ 1 / 10 ∧ t = 3 * β / 5)) →
      z ∈ Set.Ioo (11 * β / 10) (4 * β / 3) →
      13 * β / 30 ≤ z - t ∧
      qcDStar β t z = 2 * z - qcSlopeA β t z ∧
      7 * β / 5 < qcDStar β t z ∧ qcDStar β t z ≤ 2 * β ∧
      qcW * phiCap z ≤ (z ^ 2 - β ^ 2) / 2) ∧
    (∀ z : ℝ, z ∈ Set.Ioo (0.66 : ℝ) 0.80 → (z - 2 / 5) * phiCapDeriv z = phiCap z →
      let u := (3 / 5 : ℝ) ^ 2 + qcW * (z ^ 2 - (3 / 5) ^ 2)
      let D := qcDStar (3 / 5) (2 / 5) z
      let C_lam := qcW * phiCapSecondDeriv z / (2 * D ^ 2)
      let C_g := u ^ 2 * phiCapSecondDeriv z / (2 * qcW * D ^ 2)
      0.716558703073 < z ∧ z < 0.716558703074 ∧
      0.001115856038 < C_lam ∧ C_lam < 0.001115856039 ∧
      151.766032593999 < C_g ∧ C_g < 151.766032594000) :=
  ⟨qc1_part1_exists, qc1_part2_uniform, qc1_part3_cert⟩

/-- **QC2**: Exact near-contact calibration excess `R_add` and dual certificate `(χ, α)`:
for any independent posterior amplitude `V_P ∈ [0, 1]` with `β ≤ λ`, `H(β) = (1 - Δ) β^2`,
at root `H(m) - H(β) = A' (m - t)` (`m ≥ z`), the extra rate is
`R_add = v (Φ(m) - Φ(z) - Φ'(z) (m - z))` where `v = C / (m - t)`, and `(χ, α)`
certifies stops and read-zero at exact equality. -/
theorem qc2_exact_near_contact_solution
    {Ω : Type*} [Fintype Ω] (dist : FinDist Ω)
    (V_P : Ω → ℝ) (hVP : ∀ ω, V_P ω ∈ Set.Icc (0 : ℝ) 1)
    (β t z lam η m : ℝ)
    (hβ0 : 0 < β) (ht0 : 0 < t) (htβ : t < β) (hβz : β < z) (hzm : z ≤ m) (hm1 : m < 1)
    (hβlam : β ≤ lam) (_hη0 : 0 ≤ η)
    (hTan : (z - t) * phiCapDeriv z = phiCap z) :
    let Δ : ℝ := 1 - ∑ ω : Ω, dist.prob ω * (V_P ω) ^ 2
    let C : ℝ := qcW * (z - t)
    let x : ℝ := t + C
    let u : ℝ := β ^ 2 + qcW * (z ^ 2 - β ^ 2)
    let U : ℝ := u + η
    let R_0 : ℝ := qcW * phiCap z
    let H := qcPilotGain dist lam V_P
    let H' := qcPilotGainDeriv dist lam V_P
    let A' : ℝ := (U - H β) / C
    H β = (1 - Δ) * β ^ 2 ∧
    (H m - H β = A' * (m - t) →
      let v : ℝ := C / (m - t)
      let R_add : ℝ := v * phiCap m - R_0
      let χ : ℝ := ((m - t) * phiCapDeriv m - phiCap m) / ((m - t) * H' m - H m + H β)
      let α : ℝ := phiCapDeriv m - χ * H' m
      v * (m - t) = C ∧
      v * H m + (1 - v) * H β = U ∧
      R_add = v * (phiCap m - phiCap z - phiCapDeriv z * (m - z)) ∧
      ((0 : ℝ) < (m - t) * H' m - H m + H β →
        0 ≤ χ ∧
        R_0 + R_add = v * phiCap m ∧
        phiCap m - α * m - χ * H m = phiCap 0 - α * t - χ * H β ∧
        v * (phiCap m - α * m - χ * H m) + (1 - v) * (phiCap 0 - α * t - χ * H β) =
          v * phiCap m - α * x - χ * U)) := by
  intro Δ C x u U R_0 H H' A'
  have hH_beta : H β = (1 - Δ) * β ^ 2 := by
    dsimp [H, qcPilotGain]
    have hpt : ∀ ω : Ω, dist.prob ω * clippedQuadGain lam (β * V_P ω) =
        dist.prob ω * (β ^ 2 * (V_P ω) ^ 2) := by
      intro ω
      have hle : β * V_P ω ≤ lam := by nlinarith [(hVP ω).2]
      have hnn : 0 ≤ β * V_P ω := mul_nonneg hβ0.le (hVP ω).1
      unfold clippedQuadGain
      rw [abs_of_nonneg hnn, max_eq_left (sub_nonpos.mpr hle), zero_pow (by norm_num), sub_zero]
      ring
    simp_rw [hpt]
    have hsum : ∑ ω : Ω, dist.prob ω * (β ^ 2 * (V_P ω) ^ 2) =
        β ^ 2 * ∑ ω : Ω, dist.prob ω * (V_P ω) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ω _ => by ring)
    rw [hsum]
    dsimp [Δ]
    ring
  refine ⟨hH_beta, fun hroot => ?_⟩
  intro v R_add χ α
  have hzt_pos : 0 < z - t := by linarith
  have hmt_pos : 0 < m - t := by linarith
  have hC_pos : 0 < C := by dsimp [C, qcW]; linarith
  have hv_mt : v * (m - t) = C := div_mul_cancel₀ C hmt_pos.ne'
  have hv_mix : v * H m + (1 - v) * H β = U := by
    have h1 : v * (H m - H β) = v * (A' * (m - t)) := by rw [hroot]
    have h2 : v * (A' * (m - t)) = A' * (v * (m - t)) := by ring
    rw [hv_mt] at h2
    have h3 : A' * C = U - H β := div_mul_cancel₀ _ hC_pos.ne'
    linarith
  have hR_add_eq : R_add = v * (phiCap m - phiCap z - phiCapDeriv z * (m - z)) := by
    have hR0_eq : R_0 = v * (m - t) * phiCapDeriv z := by
      have hC_eq : R_0 = C * phiCapDeriv z := by
        dsimp [R_0, C]
        rw [← hTan]
        ring
      rw [hC_eq, ← hv_mt]
    have hsub : v * phiCap z + v * phiCapDeriv z * (m - z) = R_0 := by
      have hid : v * phiCap z + v * phiCapDeriv z * (m - z) =
          v * ((z - t) * phiCapDeriv z) + v * phiCapDeriv z * (m - z) := by rw [hTan]
      rw [hid]
      have hid2 : v * ((z - t) * phiCapDeriv z) + v * phiCapDeriv z * (m - z) =
          v * (m - t) * phiCapDeriv z := by ring
      linarith [hR0_eq]
    dsimp [R_add]
    linarith
  refine ⟨hv_mt, hv_mix, hR_add_eq, fun hden_pos => ?_⟩
  have hnum_nn : 0 ≤ (m - t) * phiCapDeriv m - phiCap m := by
    have hsec : phiCap m - phiCap z ≤ phiCapDeriv m * (m - z) :=
      phiCap_sub_le_deriv_mul (by linarith) hzm hm1
    have hderiv_le : phiCapDeriv z ≤ phiCapDeriv m :=
      phiCapDeriv_monoOn ⟨by linarith, by linarith⟩ ⟨by linarith, hm1⟩ hzm
    have h1 : 0 ≤ (z - t) * (phiCapDeriv m - phiCapDeriv z) :=
      mul_nonneg hzt_pos.le (by linarith)
    linarith
  have hχ_nn : 0 ≤ χ := div_nonneg hnum_nn hden_pos.le
  have hphi0 : phiCap 0 = 0 := phiCap_zero
  have htie : phiCap m - α * m - χ * H m = phiCap 0 - α * t - χ * H β := by
    rw [hphi0]
    dsimp [α, χ]
    have hden_ne : (m - t) * H' m - H m + H β ≠ 0 := hden_pos.ne'
    field_simp [hden_ne]
    ring
  have hsum_eq :
      v * (phiCap m - α * m - χ * H m) + (1 - v) * (phiCap 0 - α * t - χ * H β) =
        v * phiCap m - α * x - χ * U := by
    rw [hphi0]
    have hx_mix : v * m + (1 - v) * t = x := by
      have hx_def : x = t + C := rfl
      linarith [hv_mt]
    have hid : v * (phiCap m - α * m - χ * H m) + (1 - v) * (0 - α * t - χ * H β) =
        v * phiCap m - α * (v * m + (1 - v) * t) - χ * (v * H m + (1 - v) * H β) := by ring
    rw [hid, hx_mix, hv_mix]
  exact ⟨hχ_nn, by dsimp [R_add]; ring, htie, hsum_eq⟩

/-- **QC2a**: Second-order remainder bracket `(Φ''(z)/2)(m - z)^2 ≤ R_add/v ≤ (Φ''(m)/2)(m - z)^2`,
zero-deficit exact vanishing `R_add = 0`, and explicit known-frame root `m = z + (z - λ)^2 / (2λ - A)`
giving `R_add ~ w Φ''(z) (z - λ)^4 / (2 D_*^2)` as `λ ↑ z`. -/
theorem qc2a_mixed_quartic_leading_term :
    (∀ z m v R_0 R_add : ℝ, 0 ≤ z → z ≤ m → m < 1 → 0 ≤ v →
      R_add = v * (phiCap m - phiCap z - phiCapDeriv z * (m - z)) →
      R_0 = R_0 →
      v * (phiCapSecondDeriv z / 2) * (m - z) ^ 2 ≤ R_add ∧
      R_add ≤ v * (phiCapSecondDeriv m / 2) * (m - z) ^ 2) ∧
    (∀ z : ℝ, qcW * (phiCap z - phiCap z - phiCapDeriv z * (z - z)) = 0) ∧
    (∀ β t z lam : ℝ,
      0 < β → t < β → β ≤ lam → lam ≤ z → z < 1 →
      let A : ℝ := qcSlopeA β t z
      let D : ℝ := qcDStar β t z
      0 < 2 * lam - A →
      let m : ℝ := z + (z - lam) ^ 2 / (2 * lam - A)
      z ≤ m ∧ lam ≤ m ∧
      clippedQuadGain lam m - β ^ 2 = A * (m - t) ∧
      2 * lam - A = D - 2 * (z - lam) ∧
      (m < 1 →
        let v : ℝ := qcW * (z - t) / (m - t)
        let R_add : ℝ := v * (phiCap m - phiCap z - phiCapDeriv z * (m - z))
        let main : ℝ := qcW * phiCapSecondDeriv z * (z - lam) ^ 4 / (2 * D ^ 2)
        (v / qcW) * (D / (D - 2 * (z - lam))) ^ 2 * main ≤ R_add ∧
        R_add ≤ (v / qcW) * (phiCapSecondDeriv m / phiCapSecondDeriv z) *
          (D / (D - 2 * (z - lam))) ^ 2 * main)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z m v _R0 R_add hz0 hzm hm1 hv0 hR _
    have hb := phiCap_second_order_bracket hz0 hzm hm1
    rw [hR]
    exact ⟨by nlinarith [hb.1], by nlinarith [hb.2]⟩
  · intro z; ring
  · intro β t z lam hβ0 htβ hβlam hlamz hz1 A D h2lam m
    have hzt_pos : 0 < z - t := by linarith
    have hsq_nn : 0 ≤ (z - lam) ^ 2 / (2 * lam - A) := div_nonneg (sq_nonneg _) h2lam.le
    have hzm : z ≤ m := by dsimp [m]; linarith
    have hlamm : lam ≤ m := le_trans hlamz hzm
    have hA_eq : A * (z - t) = z ^ 2 - β ^ 2 := by
      dsimp [A, qcSlopeA]
      exact div_mul_cancel₀ _ hzt_pos.ne'
    have hD_eq : D = 2 * z - A := by
      dsimp [D, A, qcDStar, qcSlopeA]
      field_simp [hzt_pos.ne']; ring
    have h2lam_D : 2 * lam - A = D - 2 * (z - lam) := by linarith [hD_eq]
    have hroot : clippedQuadGain lam m - β ^ 2 = A * (m - t) := by
      unfold clippedQuadGain
      have hm0 : 0 ≤ m := by linarith
      rw [abs_of_nonneg hm0, max_eq_right (sub_nonneg.mpr hlamm)]
      have hdiff_m : m - z = (z - lam) ^ 2 / (2 * lam - A) := by dsimp [m]; ring
      have hid : m ^ 2 - (m - lam) ^ 2 - β ^ 2 =
          (z ^ 2 - β ^ 2) + 2 * lam * (m - z) - (z - lam) ^ 2 := by ring
      rw [hid, ← hA_eq, hdiff_m]
      dsimp [m]
      field_simp [h2lam.ne']
      ring
    refine ⟨hzm, hlamm, hroot, h2lam_D, fun hm1 => ?_⟩
    intro v R_add main
    have hz0 : 0 ≤ z := by linarith
    have hb := phiCap_second_order_bracket hz0 hzm hm1
    have hD_pos : 0 < D := by linarith
    have hphi2_z_pos : 0 < phiCapSecondDeriv z := by
      unfold phiCapSecondDeriv
      have h1 : 0 < 1 - z ^ 2 := by nlinarith
      positivity
    have hv_pos : 0 < v := by
      dsimp [v, qcW]
      exact div_pos (by linarith) (by linarith)
    have hm_sub : m - z = (z - lam) ^ 2 / (D - 2 * (z - lam)) := by
      dsimp [m]; rw [h2lam_D]; ring
    have hid_lo : (v / qcW) * (D / (D - 2 * (z - lam))) ^ 2 * main =
        v * (phiCapSecondDeriv z / 2) * (m - z) ^ 2 := by
      rw [hm_sub]
      dsimp [main, qcW]
      field_simp [hD_pos.ne', (by linarith : D - 2 * (z - lam) ≠ 0)]
    have hid_hi : (v / qcW) * (phiCapSecondDeriv m / phiCapSecondDeriv z) *
          (D / (D - 2 * (z - lam))) ^ 2 * main =
        v * (phiCapSecondDeriv m / 2) * (m - z) ^ 2 := by
      rw [hm_sub]
      dsimp [main, qcW]
      field_simp [hD_pos.ne', hphi2_z_pos.ne', (by linarith : D - 2 * (z - lam) ≠ 0)]
    rw [hid_lo, hid_hi]
    exact ⟨by dsimp [R_add]; nlinarith [hb.1], by dsimp [R_add]; nlinarith [hb.2]⟩

/-- Elementary increment bounds for `clippedQuadGain lam`:
`2 * min x₁ lam * (x₂ - x₁) ≤ clippedQuadGain lam x₂ - clippedQuadGain lam x₁ ≤ (x₂ + x₁) * (x₂ - x₁)`
and `clippedQuadGain lam x = x^2 - (max 0 (x - lam))^2` for `0 ≤ x₁ ≤ x₂`, `0 ≤ lam`. -/
lemma clippedQuadGain_eq_and_diff {lam x₁ x₂ : ℝ} (_hlam : 0 ≤ lam) (hx1 : 0 ≤ x₁) (hx12 : x₁ ≤ x₂) :
    clippedQuadGain lam x₁ = x₁ ^ 2 - (max 0 (x₁ - lam)) ^ 2 ∧
    2 * min x₁ lam * (x₂ - x₁) ≤ clippedQuadGain lam x₂ - clippedQuadGain lam x₁ ∧
    clippedQuadGain lam x₂ - clippedQuadGain lam x₁ ≤ (x₂ + x₁) * (x₂ - x₁) := by
  have heq : ∀ x : ℝ, 0 ≤ x → clippedQuadGain lam x = x ^ 2 - (max 0 (x - lam)) ^ 2 := by
    intro x hx
    unfold clippedQuadGain
    rw [abs_of_nonneg hx]
  have hx2 : 0 ≤ x₂ := le_trans hx1 hx12
  refine ⟨heq x₁ hx1, ?_, ?_⟩
  · rw [heq x₁ hx1, heq x₂ hx2]
    by_cases h1 : x₁ ≤ lam
    · have hm1 : max 0 (x₁ - lam) = 0 := max_eq_left (sub_nonpos.mpr h1)
      have hmin1 : min x₁ lam = x₁ := min_eq_left h1
      rw [hm1, hmin1, zero_pow (by norm_num), sub_zero]
      by_cases h2 : x₂ ≤ lam
      · have hm2 : max 0 (x₂ - lam) = 0 := max_eq_left (sub_nonpos.mpr h2)
        rw [hm2, zero_pow (by norm_num), sub_zero]
        nlinarith [sq_nonneg (x₂ - x₁)]
      · have hm2 : max 0 (x₂ - lam) = x₂ - lam := max_eq_right (sub_nonneg.mpr (le_of_not_ge h2))
        rw [hm2]
        have h2gt : lam < x₂ := lt_of_not_ge h2
        have hprod : 0 ≤ (lam - x₁) * (2 * x₂ - lam - x₁) := mul_nonneg (by linarith) (by linarith)
        linarith
    · have h1gt : lam < x₁ := lt_of_not_ge h1
      have h2gt : lam < x₂ := lt_of_lt_of_le h1gt hx12
      have hm1 : max 0 (x₁ - lam) = x₁ - lam := max_eq_right (sub_nonneg.mpr h1gt.le)
      have hm2 : max 0 (x₂ - lam) = x₂ - lam := max_eq_right (sub_nonneg.mpr h2gt.le)
      have hmin1 : min x₁ lam = lam := min_eq_right h1gt.le
      rw [hm1, hm2, hmin1]
      linarith
  · rw [heq x₁ hx1, heq x₂ hx2]
    by_cases h1 : x₁ ≤ lam
    · have hm1 : max 0 (x₁ - lam) = 0 := max_eq_left (sub_nonpos.mpr h1)
      rw [hm1, zero_pow (by norm_num), sub_zero]
      have hsq : 0 ≤ (max 0 (x₂ - lam)) ^ 2 := sq_nonneg _
      linarith
    · have h1gt : lam < x₁ := lt_of_not_ge h1
      have h2gt : lam < x₂ := lt_of_lt_of_le h1gt hx12
      have hm1 : max 0 (x₁ - lam) = x₁ - lam := max_eq_right (sub_nonneg.mpr h1gt.le)
      have hm2 : max 0 (x₂ - lam) = x₂ - lam := max_eq_right (sub_nonneg.mpr h2gt.le)
      rw [hm1, hm2]
      have hdiff : (x₂ ^ 2 - (x₂ - lam) ^ 2) - (x₁ ^ 2 - (x₁ - lam) ^ 2) = 2 * lam * (x₂ - x₁) := by
        ring
      rw [hdiff]
      nlinarith

private lemma qc4a_d0_slope_bounds
    {Ω : Type*} [Fintype Ω] (dist : FinDist Ω)
    (V_P : Ω → ℝ) (hVP : ∀ ω, V_P ω ∈ Set.Icc (0 : ℝ) 1)
    (β t z lam η : ℝ)
    (hβ0 : 0 < β) (ht0 : 0 < t)
    (hz_lo : 11 * β / 10 < z) (hz_hi : z < 4 * β / 3) (hzt_13 : 13 * β / 30 ≤ z - t)
    (hD_lo : 7 * β / 5 < qcDStar β t z)
    (hη0 : 0 ≤ η)
    (he_pos : 0 < Real.sqrt ((η + (β ^ 2 + qcW * (z ^ 2 - β ^ 2)) *
        (1 - ∑ ω, dist.prob ω * (V_P ω) ^ 2)) / qcW + (max 0 (z - lam)) ^ 2) / β)
    (he_ub : Real.sqrt ((η + (β ^ 2 + qcW * (z ^ 2 - β ^ 2)) *
        (1 - ∑ ω, dist.prob ω * (V_P ω) ^ 2)) / qcW + (max 0 (z - lam)) ^ 2) / β ≤ 1 / 64) :
    let Δ : ℝ := 1 - ∑ ω, dist.prob ω * (V_P ω) ^ 2
    let u : ℝ := β ^ 2 + qcW * (z ^ 2 - β ^ 2)
    let C : ℝ := qcW * (z - t)
    let d : ℝ := (η + u * Δ) / qcW + (max 0 (z - lam)) ^ 2
    let e : ℝ := Real.sqrt d / β
    let D : ℝ := qcDStar β t z
    let H := qcPilotGain dist lam V_P
    let H' := qcPilotGainDeriv dist lam V_P
    let A' : ℝ := (u + η - H β) / C
    let d₀ : ℝ := (η + u * Δ) / qcW + ∑ ω, dist.prob ω * (max 0 (z * V_P ω - lam)) ^ 2
    0 < d ∧ d = e ^ 2 * β ^ 2 ∧ 0 ≤ Δ ∧ Δ ≤ qcW * e ^ 2 ∧
    β < lam ∧ H β = (1 - Δ) * β ^ 2 ∧
    (1 - e / 384) * d ≤ d₀ ∧ d₀ ≤ d ∧
    0 ≤ A' - qcSlopeA β t z ∧ A' - qcSlopeA β t z ≤ 3 * e ^ 2 * β ∧
    4 * β / 3 ≤ H' z - A' ∧ D - 4 * e * β ≤ H' z - A' ∧
    A' * (z - t) - (H z - H β) = d₀ := by
  intro Δ u C d e D H H' A' d₀
  change 0 < e at he_pos
  change e ≤ 1 / 64 at he_ub
  have hd_pos : 0 < d := by
    have hsqrt_pos : 0 < Real.sqrt d := by
      by_contra h
      exact absurd (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hβ0.le) (not_le_of_gt he_pos)
    exact Real.sqrt_pos.mp hsqrt_pos
  have hd_eq : d = e ^ 2 * β ^ 2 := by
    dsimp [e]
    rw [div_pow, Real.sq_sqrt hd_pos.le]
    field_simp [hβ0.ne']
  have hΔ_nn : 0 ≤ Δ := by
    dsimp [Δ]
    have h1 : ∑ ω : Ω, dist.prob ω * (V_P ω) ^ 2 ≤ 1 := by
      have hpt : ∀ ω : Ω, dist.prob ω * (V_P ω) ^ 2 ≤ dist.prob ω * 1 := by
        intro ω
        exact mul_le_mul_of_nonneg_left (by nlinarith [(hVP ω).1, (hVP ω).2]) (dist.nonneg ω)
      have hs := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hpt ω)
      rw [← Finset.sum_mul, dist.sum_one, one_mul] at hs
      exact hs
    linarith
  have hu_ge : β ^ 2 ≤ u := by
    dsimp [u, qcW]; nlinarith [hz_lo]
  have hW_pos : (0 : ℝ) < qcW := by unfold qcW; norm_num
  have hΔ_ub : Δ ≤ qcW * e ^ 2 := by
    have hd_ge : u * Δ / qcW ≤ d := by
      dsimp [d]
      have h1 : u * Δ / qcW ≤ (η + u * Δ) / qcW :=
        div_le_div_of_nonneg_right (by linarith [hη0]) hW_pos.le
      linarith [sq_nonneg (max 0 (z - lam))]
    have h_uΔ : u * Δ ≤ d * qcW := (div_le_iff₀ hW_pos).mp hd_ge
    rw [hd_eq] at h_uΔ
    have hid : e ^ 2 * β ^ 2 * qcW = β ^ 2 * (qcW * e ^ 2) := by ring
    have h1 : β ^ 2 * Δ ≤ u * Δ := mul_le_mul_of_nonneg_right hu_ge hΔ_nn
    have h2 : β ^ 2 * Δ ≤ β ^ 2 * (qcW * e ^ 2) := by linarith [h_uΔ, hid, h1]
    exact le_of_mul_le_mul_left h2 (sq_pos_of_pos hβ0)
  have hmax_le : max 0 (z - lam) ≤ e * β := by
    have hsq : (max 0 (z - lam)) ^ 2 ≤ d := by
      dsimp [d]
      have h1 : 0 ≤ (η + u * Δ) / qcW :=
        div_nonneg (add_nonneg hη0 (mul_nonneg (le_trans (sq_nonneg β) hu_ge) hΔ_nn)) hW_pos.le
      linarith
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (le_max_left _ _)] at h1
    have h2 : Real.sqrt d = e * β := by
      dsimp [e]; exact (div_mul_cancel₀ _ hβ0.ne').symm
    linarith
  have hβ_lam : β < lam := by
    have h1 : z - lam ≤ e * β := le_trans (le_max_right _ _) hmax_le
    have heb : e * β ≤ β / 64 := by
      have hm := mul_le_mul_of_nonneg_right he_ub hβ0.le
      linarith
    linarith [hz_lo, h1, heb]
  have hH_beta : H β = (1 - Δ) * β ^ 2 := by
    dsimp [H, qcPilotGain]
    have hpt : ∀ ω : Ω, dist.prob ω * clippedQuadGain lam (β * V_P ω) =
        dist.prob ω * (β ^ 2 * (V_P ω) ^ 2) := by
      intro ω
      have hle : β * V_P ω ≤ lam := by nlinarith [(hVP ω).2, hβ_lam]
      have hnn : 0 ≤ β * V_P ω := mul_nonneg hβ0.le (hVP ω).1
      unfold clippedQuadGain
      rw [abs_of_nonneg hnn, max_eq_left (sub_nonpos.mpr hle), zero_pow (by norm_num), sub_zero]
      ring
    simp_rw [hpt]
    have hsum : ∑ ω : Ω, dist.prob ω * (β ^ 2 * (V_P ω) ^ 2) =
        β ^ 2 * ∑ ω : Ω, dist.prob ω * (V_P ω) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun ω _ => by ring)
    rw [hsum]; dsimp [Δ]; ring
  have hd₀_le : d₀ ≤ d := by
    dsimp [d₀, d]
    have hpt : ∀ ω : Ω, dist.prob ω * (max 0 (z * V_P ω - lam)) ^ 2 ≤
        dist.prob ω * (max 0 (z - lam)) ^ 2 := by
      intro ω
      refine mul_le_mul_of_nonneg_left ?_ (dist.nonneg ω)
      refine pow_le_pow_left₀ (le_max_left _ _) (max_le (le_max_left _ _) ?_) 2
      have hle : z * V_P ω - lam ≤ z - lam := by nlinarith [hz_lo, (hVP ω).2]
      exact le_trans hle (le_max_right _ _)
    have hs := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hpt ω)
    have hr : ∑ ω : Ω, dist.prob ω * (max 0 (z - lam)) ^ 2 = (max 0 (z - lam)) ^ 2 := by
      rw [← Finset.sum_mul, dist.sum_one, one_mul]
    linarith
  have hd₀_lo : (1 - e / 384) * d ≤ d₀ := by
    have hdiff_pt : ∀ ω : Ω,
        dist.prob ω * ((max 0 (z - lam)) ^ 2 - (max 0 (z * V_P ω - lam)) ^ 2) ≤
          dist.prob ω * (2 * (max 0 (z - lam)) * z * (1 - (V_P ω) ^ 2)) := by
      intro ω
      refine mul_le_mul_of_nonneg_left ?_ (dist.nonneg ω)
      set a1 : ℝ := max 0 (z - lam)
      set a2 : ℝ := max 0 (z * V_P ω - lam)
      have hz_nn : 0 ≤ z := by linarith only [hβ0, hz_lo]
      have hzv_le : z * V_P ω ≤ z := mul_le_of_le_one_right hz_nn (hVP ω).2
      have ha12 : a2 ≤ a1 := max_le (le_max_left _ _) (le_trans (by linarith only [hzv_le]) (le_max_right _ _))
      have ha_diff : a1 - a2 ≤ z * (1 - V_P ω) := by
        by_cases hzlam : z ≤ lam
        · have ha10 : a1 = 0 := max_eq_left (sub_nonpos.mpr hzlam)
          have ha20 : a2 = 0 := max_eq_left (sub_nonpos.mpr (by linarith only [hzv_le, hzlam]))
          rw [ha10, ha20, sub_zero]
          exact mul_nonneg hz_nn (by linarith only [(hVP ω).2])
        · have hzlam_gt : lam < z := lt_of_not_ge hzlam
          have ha1_eq : a1 = z - lam := max_eq_right (sub_nonneg.mpr hzlam_gt.le)
          have ha2_ge : z * V_P ω - lam ≤ a2 := le_max_right _ _
          linarith only [ha1_eq, ha2_ge]
      have h1v : 1 - V_P ω ≤ 1 - (V_P ω) ^ 2 := by
        have hnn : 0 ≤ V_P ω * (1 - V_P ω) := mul_nonneg (hVP ω).1 (sub_nonneg.mpr (hVP ω).2)
        have hid : (1 - (V_P ω) ^ 2) - (1 - V_P ω) = V_P ω * (1 - V_P ω) := by ring
        linarith only [hnn, hid]
      have hsq_diff : a1 ^ 2 - a2 ^ 2 = (a1 + a2) * (a1 - a2) := by ring
      rw [hsq_diff]
      have hsum_a : a1 + a2 ≤ 2 * a1 := by linarith only [ha12]
      have ha1_nn : 0 ≤ a1 := le_max_left _ _
      have ha2_nn : 0 ≤ a2 := le_max_left _ _
      have hprod1 : (a1 + a2) * (a1 - a2) ≤ (2 * a1) * (z * (1 - V_P ω)) :=
        mul_le_mul hsum_a ha_diff (sub_nonneg.mpr ha12) (by linarith only [ha1_nn])
      have hprod2 : (2 * a1) * (z * (1 - V_P ω)) ≤ 2 * a1 * z * (1 - (V_P ω) ^ 2) := by
        have hnn : 0 ≤ 2 * a1 * z := mul_nonneg (by linarith only [ha1_nn]) hz_nn
        have hmul := mul_le_mul_of_nonneg_left h1v hnn
        have hid : (2 * a1) * (z * (1 - V_P ω)) = 2 * a1 * z * (1 - V_P ω) := by ring
        linarith only [hmul, hid]
      linarith only [hprod1, hprod2]
    have hsum := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hdiff_pt ω)
    have hlhs : ∑ ω : Ω, dist.prob ω * ((max 0 (z - lam)) ^ 2 - (max 0 (z * V_P ω - lam)) ^ 2) =
        d - d₀ := by
      dsimp [d, d₀]
      have hpt : ∀ ω : Ω, dist.prob ω * ((max 0 (z - lam)) ^ 2 - (max 0 (z * V_P ω - lam)) ^ 2) =
          dist.prob ω * (max 0 (z - lam)) ^ 2 - dist.prob ω * (max 0 (z * V_P ω - lam)) ^ 2 :=
        fun ω => by ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, dist.sum_one, one_mul]
      ring
    have hrhs : ∑ ω : Ω, dist.prob ω * (2 * (max 0 (z - lam)) * z * (1 - (V_P ω) ^ 2)) =
        2 * (max 0 (z - lam)) * z * Δ := by
      dsimp [Δ]
      have hpt : ∀ ω : Ω, dist.prob ω * (2 * (max 0 (z - lam)) * z * (1 - (V_P ω) ^ 2)) =
          (2 * (max 0 (z - lam)) * z) * (dist.prob ω - dist.prob ω * (V_P ω) ^ 2) := fun ω => by ring
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, dist.sum_one]
    have hbound : 2 * (max 0 (z - lam)) * z * Δ ≤ (e / 384) * d := by
      have h1 : 2 * (max 0 (z - lam)) * z ≤ 2 * (e * β) * (4 * β / 3) := by
        have hm0 : 0 ≤ max 0 (z - lam) := le_max_left _ _
        have hz_nn : 0 ≤ z := by linarith only [hβ0, hz_lo]
        have hm1 : 2 * max 0 (z - lam) ≤ 2 * (e * β) := by linarith only [hmax_le]
        exact mul_le_mul hm1 hz_hi.le hz_nn (mul_nonneg (by norm_num) (mul_nonneg he_pos.le hβ0.le))
      have h2 : 2 * (max 0 (z - lam)) * z * Δ ≤ 2 * (e * β) * (4 * β / 3) * (qcW * e ^ 2) :=
        mul_le_mul h1 hΔ_ub hΔ_nn
          (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg he_pos.le hβ0.le)) (by linarith only [hβ0]))
      have hid : 2 * (e * β) * (4 * β / 3) * (qcW * e ^ 2) = (8 / 3 : ℝ) * e * β ^ 2 * (qcW * e ^ 2) := by ring
      have h3 : (8 / 3 : ℝ) * e * β ^ 2 * (qcW * e ^ 2) = (e / 384) * d := by
        rw [hd_eq]; unfold qcW; ring
      linarith only [h2, hid, h3]
    linarith only [hsum, hlhs, hrhs, hbound]
  have hzt_pos : 0 < z - t := by linarith only [hβ0, hzt_13]
  have hC_pos : 0 < C := mul_pos hW_pos hzt_pos
  have hA_diff : 0 ≤ A' - qcSlopeA β t z ∧ A' - qcSlopeA β t z ≤ 3 * e ^ 2 * β := by
    have heq : A' - qcSlopeA β t z = (η + β ^ 2 * Δ) / C := by
      dsimp [A', C, qcSlopeA]
      rw [hH_beta]
      dsimp [u]
      field_simp [hW_pos.ne', hzt_pos.ne']
      ring
    rw [heq]
    have hnum_nn : 0 ≤ η + β ^ 2 * Δ := add_nonneg hη0 (mul_nonneg (sq_nonneg β) hΔ_nn)
    have hnum_ub : η + β ^ 2 * Δ ≤ qcW * d := by
      have h_div : (η + u * Δ) / qcW ≤ d := by
        dsimp [d]; linarith only [sq_nonneg (max 0 (z - lam))]
      have h_mul : η + u * Δ ≤ d * qcW := (div_le_iff₀ hW_pos).mp h_div
      have h1 : β ^ 2 * Δ ≤ u * Δ := mul_le_mul_of_nonneg_right hu_ge hΔ_nn
      linarith only [h_mul, h1]
    have hC_lo : qcW * (13 * β / 30) ≤ C := mul_le_mul_of_nonneg_left hzt_13 hW_pos.le
    have hdiv_ub : (η + β ^ 2 * Δ) / C ≤ (qcW * d) / (qcW * (13 * β / 30)) :=
      div_le_div₀ (mul_nonneg hW_pos.le hd_pos.le) hnum_ub
        (mul_pos hW_pos (by linarith only [hβ0])) hC_lo
    have hrhs_eq : (qcW * d) / (qcW * (13 * β / 30)) = (30 / 13 : ℝ) * e ^ 2 * β := by
      rw [hd_eq]; field_simp [hW_pos.ne', hβ0.ne']
    have h30_3 : (30 / 13 : ℝ) * e ^ 2 * β ≤ 3 * e ^ 2 * β := by
      have hnn : 0 ≤ e ^ 2 * β := mul_nonneg (sq_nonneg e) hβ0.le
      linarith only [hnn]
    exact ⟨div_nonneg hnum_nn hC_pos.le, le_trans hdiv_ub (le_trans hrhs_eq.le h30_3)⟩
  have hHz_lo : 2 * z - 3 * e * β ≤ H' z := by
    have hz_nn : 0 ≤ z := by linarith only [hβ0, hz_lo]
    have hpt : ∀ ω : Ω,
        dist.prob ω * (2 * z - 2 * V_P ω * min (z * V_P ω) lam) ≤
          dist.prob ω * (2 * z * (1 - (V_P ω) ^ 2) + 2 * max 0 (z - lam)) := by
      intro ω
      refine mul_le_mul_of_nonneg_left ?_ (dist.nonneg ω)
      have h1 : z * V_P ω - min (z * V_P ω) lam = max 0 (z * V_P ω - lam) := by
        rcases le_total (z * V_P ω) lam with hle | hge
        · rw [min_eq_left hle, max_eq_left (sub_nonpos.mpr hle)]; ring
        · rw [min_eq_right hge, max_eq_right (sub_nonneg.mpr hge)]
      have h2 : 2 * V_P ω * max 0 (z * V_P ω - lam) ≤ 2 * max 0 (z - lam) := by
        have hzv_le : z * V_P ω ≤ z := mul_le_of_le_one_right hz_nn (hVP ω).2
        have hm_le : max 0 (z * V_P ω - lam) ≤ max 0 (z - lam) :=
          max_le (le_max_left _ _) (le_trans (by linarith only [hzv_le]) (le_max_right _ _))
        have h1m : 2 * V_P ω * max 0 (z * V_P ω - lam) ≤ 2 * V_P ω * max 0 (z - lam) :=
          mul_le_mul_of_nonneg_left hm_le (by linarith only [(hVP ω).1])
        have h2m : 2 * V_P ω * max 0 (z - lam) ≤ 2 * 1 * max 0 (z - lam) :=
          mul_le_mul_of_nonneg_right (by linarith only [(hVP ω).2]) (le_max_left _ _)
        linarith only [h1m, h2m]
      have hid : 2 * z - 2 * V_P ω * min (z * V_P ω) lam =
          2 * z * (1 - (V_P ω) ^ 2) + 2 * V_P ω * (z * V_P ω - min (z * V_P ω) lam) := by ring
      rw [hid, h1]
      linarith only [h2]
    have hs := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hpt ω)
    have hlhs : ∑ ω : Ω, dist.prob ω * (2 * z - 2 * V_P ω * min (z * V_P ω) lam) = 2 * z - H' z := by
      dsimp [H', qcPilotGainDeriv]
      have h1 : ∀ ω : Ω, dist.prob ω * (2 * z - 2 * V_P ω * min (z * V_P ω) lam) =
          dist.prob ω * (2 * z) - dist.prob ω * (2 * V_P ω * min (z * V_P ω) lam) := fun ω => by ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, dist.sum_one, one_mul]
    have hrhs : ∑ ω : Ω, dist.prob ω * (2 * z * (1 - (V_P ω) ^ 2) + 2 * max 0 (z - lam)) =
        2 * z * Δ + 2 * max 0 (z - lam) := by
      dsimp [Δ]
      have h1 : ∀ ω : Ω, dist.prob ω * (2 * z * (1 - (V_P ω) ^ 2) + 2 * max 0 (z - lam)) =
          (2 * z) * (dist.prob ω - dist.prob ω * (V_P ω) ^ 2) + dist.prob ω * (2 * max 0 (z - lam)) :=
        fun ω => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, dist.sum_one]
      rw [← Finset.sum_mul, dist.sum_one, one_mul]
    have hbd : 2 * z * Δ + 2 * max 0 (z - lam) ≤ 3 * e * β := by
      have h2zΔ : 2 * z * Δ ≤ (8 / 3 : ℝ) * β * (qcW * e ^ 2) := by
        have h1 : 2 * z ≤ 8 * β / 3 := by linarith only [hz_hi]
        have hm := mul_le_mul h1 hΔ_ub hΔ_nn (by linarith only [hβ0])
        have hid : 8 * β / 3 * (qcW * e ^ 2) = 8 / 3 * β * (qcW * e ^ 2) := by ring
        linarith only [hm, hid]
      have hw : (8 / 3 : ℝ) * qcW * e ^ 2 ≤ e := by
        unfold qcW
        have he2 : e ^ 2 ≤ e / 64 := by
          have hm := mul_le_mul_of_nonneg_left he_ub he_pos.le
          linarith only [hm, sq e]
        linarith only [he2, he_pos]
      have h1 : (8 / 3 : ℝ) * β * (qcW * e ^ 2) ≤ e * β := by
        have hid : (8 / 3 : ℝ) * β * (qcW * e ^ 2) = (8 / 3 * qcW * e ^ 2) * β := by ring
        have hm := mul_le_mul_of_nonneg_right hw hβ0.le
        linarith only [hid, hm]
      linarith only [h2zΔ, h1, hmax_le]
    linarith only [hs, hlhs, hrhs, hbd]
  have hD_eq : D = 2 * z - qcSlopeA β t z := by
    dsimp [D]; unfold qcDStar qcSlopeA; field_simp [hzt_pos.ne']; ring
  have he_sq_le : e ^ 2 ≤ e / 64 := by
    have hm := mul_le_mul_of_nonneg_left he_ub he_pos.le
    linarith only [hm, sq e]
  have hD_slope : D - 4 * e * β ≤ H' z - A' := by
    have he2 : 3 * e ^ 2 ≤ e := by linarith only [he_sq_le, he_pos]
    have he2b : 3 * e ^ 2 * β ≤ e * β := mul_le_mul_of_nonneg_right he2 hβ0.le
    linarith only [hD_eq, hA_diff.2, hHz_lo, he2b]
  have hslope_diff : 4 * β / 3 ≤ H' z - A' := by
    have h1 : (3 * e + 3 * e ^ 2) * β ≤ (4 / 64 : ℝ) * β := by
      have h3e2 : 3 * e ^ 2 ≤ e := by linarith only [he_sq_le, he_pos]
      exact mul_le_mul_of_nonneg_right (by linarith only [h3e2, he_ub]) hβ0.le
    have h2 : (4 / 64 : ℝ) * β ≤ (7 / 5 - 4 / 3) * β :=
      mul_le_mul_of_nonneg_right (by norm_num) hβ0.le
    have hid : 3 * e * β + 3 * e ^ 2 * β = (3 * e + 3 * e ^ 2) * β := by ring
    linarith only [hD_eq, hA_diff.2, hHz_lo, hD_lo, h1, h2, hid]
  have hHz_sub_eq : A' * (z - t) - (H z - H β) = d₀ := by
    have hHz_eq : H z = (1 - Δ) * z ^ 2 - ∑ ω : Ω, dist.prob ω * (max 0 (z * V_P ω - lam)) ^ 2 := by
      dsimp [H, qcPilotGain]
      have hpt : ∀ ω : Ω, dist.prob ω * clippedQuadGain lam (z * V_P ω) =
          dist.prob ω * (z ^ 2 * (V_P ω) ^ 2) - dist.prob ω * (max 0 (z * V_P ω - lam)) ^ 2 := by
        intro ω
        have hnn : 0 ≤ z * V_P ω := mul_nonneg (by linarith) (hVP ω).1
        rw [(clippedQuadGain_eq_and_diff (le_trans hβ0.le hβ_lam.le) hnn (le_refl _)).1]
        ring
      simp_rw [hpt, Finset.sum_sub_distrib]
      have hsum : ∑ ω : Ω, dist.prob ω * (z ^ 2 * (V_P ω) ^ 2) = (1 - Δ) * z ^ 2 := by
        dsimp [Δ]; have h1 : ∑ ω : Ω, dist.prob ω * (z ^ 2 * (V_P ω) ^ 2) =
            z ^ 2 * ∑ ω : Ω, dist.prob ω * (V_P ω) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun ω _ => by ring)
        rw [h1]; ring
      rw [hsum]
    have hAC : A' * (z - t) = (u + η - (1 - Δ) * β ^ 2) / qcW := by
      dsimp [A', C]; rw [hH_beta]
      field_simp [hW_pos.ne', hzt_pos.ne']
    rw [hAC, hHz_eq, hH_beta]
    dsimp [u, d₀]
    field_simp [hW_pos.ne']
    ring
  exact ⟨hd_pos, hd_eq, hΔ_nn, hΔ_ub, hβ_lam, hH_beta, hd₀_lo, hd₀_le,
    hA_diff.1, hA_diff.2, hslope_diff, hD_slope, hHz_sub_eq⟩

private lemma qc4a_root_bracket
    {Ω : Type*} [Fintype Ω] (dist : FinDist Ω)
    (V_P : Ω → ℝ) (hVP : ∀ ω, V_P ω ∈ Set.Icc (0 : ℝ) 1)
    (β t z lam A' d e d₀ : ℝ)
    (hβ0 : 0 < β) (hβ_ub : β ≤ 3 / 5) (ht0 : 0 < t) (hzt_pos : 0 < z - t)
    (hz_hi : z < 4 * β / 3) (hD_lo : 7 * β / 5 < qcDStar β t z)
    (hlam0 : 0 ≤ lam) (he_pos : 0 < e) (he_ub : e ≤ 1 / 64)
    (hd_pos : 0 < d) (hd_eq : d = e ^ 2 * β ^ 2)
    (hd₀_lo : (1 - e / 384) * d ≤ d₀) (hd₀_le : d₀ ≤ d)
    (hA_lo : 0 ≤ A' - qcSlopeA β t z)
    (hslope_diff : 4 * β / 3 ≤ qcPilotGainDeriv dist lam V_P z - A')
    (hD_slope : qcDStar β t z - 4 * e * β ≤ qcPilotGainDeriv dist lam V_P z - A')
    (hHz_sub_eq : A' * (z - t) - (qcPilotGain dist lam V_P z - qcPilotGain dist lam V_P β) = d₀) :
    let H := qcPilotGain dist lam V_P
    let H' := qcPilotGainDeriv dist lam V_P
    let D := qcDStar β t z
    ∃ m ∈ Set.Icc z (z + 3 * d / (4 * β)),
      H m - H β = A' * (m - t) ∧ m < 0.801 ∧ 0 < m - z ∧
      1 - e / 16 ≤ (m - z) * D / d ∧ (m - z) * D / d ≤ 1 + 4 * e ∧
      H' z ≤ H' m := by
  intro H H' D
  have hz0 : 0 ≤ z := by linarith [hzt_pos, ht0]
  have hH_mono_bounds : ∀ b₁ b₂ : ℝ, 0 ≤ b₁ → b₁ ≤ b₂ →
      H' b₁ * (b₂ - b₁) ≤ H b₂ - H b₁ ∧ H b₂ - H b₁ ≤ (b₂ + b₁) * (b₂ - b₁) := by
    intro b₁ b₂ hb1 hb12
    have hpt1 : ∀ ω : Ω, dist.prob ω * (2 * V_P ω * min (b₁ * V_P ω) lam * (b₂ - b₁)) ≤
        dist.prob ω * (clippedQuadGain lam (b₂ * V_P ω) - clippedQuadGain lam (b₁ * V_P ω)) := by
      intro ω
      refine mul_le_mul_of_nonneg_left ?_ (dist.nonneg ω)
      have hc := (clippedQuadGain_eq_and_diff hlam0 (mul_nonneg hb1 (hVP ω).1)
        (mul_le_mul_of_nonneg_right hb12 (hVP ω).1)).2.1
      linarith
    have hpt2 : ∀ ω : Ω,
        dist.prob ω * (clippedQuadGain lam (b₂ * V_P ω) - clippedQuadGain lam (b₁ * V_P ω)) ≤
          dist.prob ω * ((b₂ + b₁) * (b₂ - b₁)) := by
      intro ω
      refine mul_le_mul_of_nonneg_left ?_ (dist.nonneg ω)
      have hc := (clippedQuadGain_eq_and_diff hlam0 (mul_nonneg hb1 (hVP ω).1)
        (mul_le_mul_of_nonneg_right hb12 (hVP ω).1)).2.2
      have h1 : (b₂ * V_P ω + b₁ * V_P ω) * (b₂ * V_P ω - b₁ * V_P ω) =
          (V_P ω) ^ 2 * ((b₂ + b₁) * (b₂ - b₁)) := by ring
      have h2 : (V_P ω) ^ 2 * ((b₂ + b₁) * (b₂ - b₁)) ≤ (b₂ + b₁) * (b₂ - b₁) := by
        have hnn : 0 ≤ (b₂ + b₁) * (b₂ - b₁) := mul_nonneg (by linarith) (sub_nonneg.mpr hb12)
        have hv2 : (V_P ω) ^ 2 ≤ 1 := by nlinarith [(hVP ω).1, (hVP ω).2]
        exact mul_le_of_le_one_left hnn hv2
      linarith
    have hs1 := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hpt1 ω)
    have hs2 := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hpt2 ω)
    have hhl : ∑ ω : Ω, dist.prob ω * (2 * V_P ω * min (b₁ * V_P ω) lam * (b₂ - b₁)) =
        H' b₁ * (b₂ - b₁) := by
      dsimp [H', qcPilotGainDeriv]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun ω _ => by ring)
    have hhm : ∑ ω : Ω, dist.prob ω * (clippedQuadGain lam (b₂ * V_P ω) - clippedQuadGain lam (b₁ * V_P ω)) =
        H b₂ - H b₁ := by
      dsimp [H, qcPilotGain]
      have h1 : ∀ ω : Ω, dist.prob ω * (clippedQuadGain lam (b₂ * V_P ω) - clippedQuadGain lam (b₁ * V_P ω)) =
          dist.prob ω * clippedQuadGain lam (b₂ * V_P ω) - dist.prob ω * clippedQuadGain lam (b₁ * V_P ω) :=
        fun ω => by ring
      simp_rw [h1, Finset.sum_sub_distrib]
    have hhr : ∑ ω : Ω, dist.prob ω * ((b₂ + b₁) * (b₂ - b₁)) = (b₂ + b₁) * (b₂ - b₁) := by
      rw [← Finset.sum_mul, dist.sum_one, one_mul]
    exact ⟨by linarith [hs1, hhl, hhm], by linarith [hs2, hhm, hhr]⟩
  have hH_cont : Continuous H := by
    dsimp [H, qcPilotGain]
    refine continuous_finsetSum Finset.univ (fun ω _ => continuous_const.mul ?_)
    have hfun : (fun b : ℝ => clippedQuadGain lam (b * V_P ω)) =
        fun b : ℝ => (b * V_P ω) ^ 2 - (max 0 (|b * V_P ω| - lam)) ^ 2 := rfl
    rw [hfun]
    exact ((continuous_id.mul continuous_const).pow 2).sub
      ((continuous_const.max (((continuous_id.mul continuous_const).abs).sub continuous_const)).pow 2)
  set y_hi : ℝ := z + 3 * d / (4 * β)
  have hz_y : z ≤ y_hi := by
    have hnn : 0 ≤ 3 * d / (4 * β) := div_nonneg (by linarith [hd_pos]) (by linarith [hβ0])
    dsimp [y_hi]; linarith
  have hG_lo : H z - H β - A' * (z - t) ≤ 0 := by
    have hd0_nn : 0 ≤ d₀ := by linarith [mul_pos (by linarith [he_ub] : 0 < 1 - e / 384) hd_pos, hd₀_lo]
    linarith [hHz_sub_eq, hd0_nn]
  have hG_hi : 0 ≤ H y_hi - H β - A' * (y_hi - t) := by
    have hm1 := (hH_mono_bounds z y_hi hz0 hz_y).1
    have hdiff : y_hi - z = 3 * d / (4 * β) := by dsimp [y_hi]; ring
    have h1 : H' z * (y_hi - z) - A' * (y_hi - z) = (H' z - A') * (3 * d / (4 * β)) := by
      rw [hdiff]; ring
    have h2 : (4 * β / 3) * (3 * d / (4 * β)) ≤ (H' z - A') * (3 * d / (4 * β)) :=
      mul_le_mul_of_nonneg_right hslope_diff (div_nonneg (by linarith [hd_pos]) (by linarith [hβ0]))
    have h3 : (4 * β / 3) * (3 * d / (4 * β)) = d := by
      field_simp [hβ0.ne']
    linarith
  have hG_cont : ContinuousOn (fun y : ℝ => H y - H β - A' * (y - t)) (Set.Icc z y_hi) :=
    ((hH_cont.sub continuous_const).sub
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  obtain ⟨m, hm_mem, hm_eq⟩ := intermediate_value_Icc hz_y hG_cont ⟨hG_lo, hG_hi⟩
  have hm_root : H m - H β = A' * (m - t) := by linarith
  have hξ_ub : m - z ≤ 3 * d / (4 * β) := by dsimp [y_hi] at hm_mem; linarith [hm_mem.2]
  have hm_lt_0801 : m < 0.801 := by
    have hz_45 : z < 4 / 5 := by nlinarith
    have hξ_num : m - z ≤ 9 / 81920 := by
      have h1 : 3 * d / (4 * β) = 3 * e ^ 2 * β / 4 := by
        rw [hd_eq]; field_simp [hβ0.ne']
      nlinarith [sq_nonneg e]
    linarith
  have hξ_pos : 0 < m - z := by
    by_contra hle
    have hm_eq_z : m = z := le_antisymm (by linarith [le_of_not_gt hle]) hm_mem.1
    subst hm_eq_z
    have hd0_zero : d₀ = 0 := by linarith
    have hd_pos' : 0 < (1 - e / 384) * d := mul_pos (by linarith) hd_pos
    linarith
  set ξ : ℝ := m - z
  have hm_slope := hH_mono_bounds z m hz0 hm_mem.1
  have hroot_z : H m - H z - A' * ξ = d₀ := by
    have hid : H m - H z - A' * (m - z) = (H m - H β - A' * (m - t)) + (A' * (z - t) - (H z - H β)) := by
      ring
    linarith [hm_root, hHz_sub_eq]
  have hξ_lo_ineq : (D - 4 * e * β) * ξ ≤ d₀ := by
    have h1 : (H' z - A') * ξ ≤ d₀ := by linarith [hm_slope.1]
    exact le_trans (mul_le_mul_of_nonneg_right hD_slope hξ_pos.le) h1
  have hD_eq : D = 2 * z - qcSlopeA β t z := by
    dsimp [D]; unfold qcDStar qcSlopeA; field_simp [hzt_pos.ne']; ring
  have hξ_hi_ineq : d₀ ≤ (D + 2 * e ^ 2 * β) * ξ := by
    have h1 : d₀ ≤ (2 * z + ξ - A') * ξ := by
      have hm2 : H m - H z ≤ (2 * z + ξ) * ξ := by
        have hid : m + z = 2 * z + ξ := by dsimp [ξ]; ring
        linarith [hm_slope.2]
      linarith
    have h2 : 2 * z + ξ - A' ≤ D + 2 * e ^ 2 * β := by
      have hξ_e2 : ξ ≤ (3 / 4 : ℝ) * e ^ 2 * β := by
        have h1 : 3 * d / (4 * β) = (3 / 4 : ℝ) * e ^ 2 * β := by
          rw [hd_eq]; field_simp [hβ0.ne']
        linarith [hξ_ub]
      have h34 : (3 / 4 : ℝ) * e ^ 2 * β ≤ 2 * e ^ 2 * β :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg e)) hβ0.le
      linarith [hD_eq, hA_lo, hξ_e2, h34]
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 hξ_pos.le)
  have hD_pos : 0 < D := by linarith
  have hbracket_lo : 1 - e / 16 ≤ ξ * D / d := by
    have h2eb : 2 * e ^ 2 * β ≤ 2 * e ^ 2 * D :=
      mul_le_mul_of_nonneg_left (by linarith [hD_lo, hβ0]) (by positivity)
    have hstep1 : (1 - e / 384) * d ≤ (1 + 2 * e ^ 2) * (ξ * D) := by
      have h1 : d₀ ≤ (D + 2 * e ^ 2 * D) * ξ :=
        le_trans hξ_hi_ineq (mul_le_mul_of_nonneg_right (by linarith [h2eb]) hξ_pos.le)
      have h2 : (D + 2 * e ^ 2 * D) * ξ = (1 + 2 * e ^ 2) * (ξ * D) := by ring
      linarith [hd₀_lo, h1, h2]
    have hstep2 : (1 - e / 16) * (1 + 2 * e ^ 2) ≤ 1 - e / 384 := by
      have hp : (1 - e / 384) - (1 - e / 16) * (1 + 2 * e ^ 2) =
          e * ((23 / 384 - 2 * e) + e ^ 2 / 8) := by ring
      have hnn : 0 ≤ e * ((23 / 384 - 2 * e) + e ^ 2 / 8) :=
        mul_nonneg he_pos.le (add_nonneg (by linarith [he_ub]) (by positivity))
      linarith [hp, hnn]
    have hstep3 : (1 - e / 16) * d ≤ ξ * D := by
      have h1 : (1 + 2 * e ^ 2) * ((1 - e / 16) * d) ≤ (1 - e / 384) * d := by
        have hmul := mul_le_mul_of_nonneg_right hstep2 hd_pos.le
        have hid : (1 + 2 * e ^ 2) * ((1 - e / 16) * d) = (1 - e / 16) * (1 + 2 * e ^ 2) * d := by ring
        linarith [hmul, hid]
      exact le_of_mul_le_mul_left (le_trans h1 hstep1) (by positivity)
    rw [le_div_iff₀ hd_pos]
    exact hstep3
  have hbracket_hi : ξ * D / d ≤ 1 + 4 * e := by
    have h4eb : 4 * e * β ≤ 3 * e * D := by
      have h43 : 4 * β ≤ 3 * D := by linarith [hD_lo]
      have hm := mul_le_mul_of_nonneg_left h43 he_pos.le
      have hl : e * (4 * β) = 4 * e * β := by ring
      have hr : e * (3 * D) = 3 * e * D := by ring
      linarith [hm, hl, hr]
    have h1 : D * (1 - 3 * e) * ξ ≤ d := by
      have h3 : D * (1 - 3 * e) ≤ D - 4 * e * β := by linarith
      exact le_trans (mul_le_mul_of_nonneg_right h3 hξ_pos.le) (le_trans hξ_lo_ineq hd₀_le)
    have h2 : 1 ≤ (1 - 3 * e) * (1 + 4 * e) := by
      have hp : (1 - 3 * e) * (1 + 4 * e) - 1 = e * (1 - 12 * e) := by ring
      have hnn : 0 ≤ e * (1 - 12 * e) := mul_nonneg he_pos.le (by linarith [he_ub])
      linarith [hp, hnn]
    have h3 : ξ * D ≤ (1 + 4 * e) * d := by
      have h4 : (1 - 3 * e) * (ξ * D) ≤ (1 - 3 * e) * ((1 + 4 * e) * d) := by
        have hdle : d ≤ (1 - 3 * e) * (1 + 4 * e) * d := le_mul_of_one_le_left hd_pos.le h2
        have hl : (1 - 3 * e) * (ξ * D) = D * (1 - 3 * e) * ξ := by ring
        have hr : (1 - 3 * e) * ((1 + 4 * e) * d) = (1 - 3 * e) * (1 + 4 * e) * d := by ring
        linarith [h1, hdle, hl, hr]
      exact le_of_mul_le_mul_left h4 (by linarith [he_ub])
    rw [div_le_iff₀ hd_pos]
    exact h3
  have hHz_Hm : H' z ≤ H' m := by
    dsimp [H', qcPilotGainDeriv]
    refine Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left ?_ (dist.nonneg ω))
    have hV0 : 0 ≤ V_P ω := (hVP ω).1
    exact mul_le_mul_of_nonneg_left (min_le_min (mul_le_mul_of_nonneg_right hm_mem.1 hV0) le_rfl) (by linarith)
  exact ⟨m, hm_mem, hm_root, hm_lt_0801, hξ_pos, hbracket_lo, hbracket_hi, hHz_Hm⟩

private lemma qc4a_ratio_and_dual
    {Ω : Type*} [Fintype Ω] (dist : FinDist Ω)
    (V_P : Ω → ℝ) (hVP : ∀ ω, V_P ω ∈ Set.Icc (0 : ℝ) 1)
    (β t z lam m A' d e : ℝ)
    (hβ0 : 0 < β) (ht0 : 0 < t) (ht_ub : t ≤ 2 * β / 3)
    (hz_lo : 11 * β / 10 < z) (hzt_13 : 13 * β / 30 ≤ z - t)
    (hD_lo : 7 * β / 5 < qcDStar β t z) (_hD_hi : qcDStar β t z ≤ 2 * β)
    (hTan : (z - t) * phiCapDeriv z = phiCap z)
    (he_pos : 0 < e) (he_ub : e ≤ 1 / 64)
    (hd_pos : 0 < d) (hd_eq : d = e ^ 2 * β ^ 2)
    (hzm : z ≤ m) (hξ_pos : 0 < m - z) (hξ_ub : m - z ≤ 3 * d / (4 * β))
    (hm_lt_0801 : m < 0.801)
    (hm_root : qcPilotGain dist lam V_P m - qcPilotGain dist lam V_P β = A' * (m - t))
    (hslope_diff : 4 * β / 3 ≤ qcPilotGainDeriv dist lam V_P z - A')
    (hHz_Hm : qcPilotGainDeriv dist lam V_P z ≤ qcPilotGainDeriv dist lam V_P m)
    (hbracket_lo : 1 - e / 16 ≤ (m - z) * qcDStar β t z / d)
    (hbracket_hi : (m - z) * qcDStar β t z / d ≤ 1 + 4 * e) :
    let C : ℝ := qcW * (z - t)
    let D : ℝ := qcDStar β t z
    let H := qcPilotGain dist lam V_P
    let H' := qcPilotGainDeriv dist lam V_P
    let v : ℝ := C / (m - t)
    let χ : ℝ := ((m - t) * phiCapDeriv m - phiCap m) / ((m - t) * H' m - H m + H β)
    let α : ℝ := phiCapDeriv m - χ * H' m
    let R_add : ℝ := v * (phiCap m - phiCap z - phiCapDeriv z * (m - z))
    let main : ℝ := qcW * phiCapSecondDeriv z * d ^ 2 / (2 * D ^ 2)
    0 ≤ χ ∧ χ ≤ 2 * e ^ 2 ∧ β < α ∧ χ * β ^ 2 < α * (β - t) ∧
    1 - e / 4 ≤ R_add / main ∧ R_add / main ≤ 1 + 9 * e := by
  intro C D H H' v χ α R_add main
  set ξ : ℝ := m - z
  have hzt_pos : 0 < z - t := by linarith
  have hmt_pos : 0 < m - t := by linarith
  have hW_pos : (0 : ℝ) < qcW := by unfold qcW; norm_num
  have hC_pos : 0 < C := mul_pos hW_pos hzt_pos
  have hD_pos : 0 < D := by linarith
  have hden_eq : (m - t) * H' m - H m + H β = (m - t) * (H' m - A') := by
    have hid : (m - t) * H' m - H m + H β = (m - t) * H' m - (H m - H β) := by ring
    rw [hid, hm_root]
    ring
  have hden_lo : (m - t) * (4 * β / 3) ≤ (m - t) * H' m - H m + H β := by
    rw [hden_eq]
    exact mul_le_mul_of_nonneg_left (by linarith [hHz_Hm, hslope_diff]) hmt_pos.le
  have hden_pos : 0 < (m - t) * H' m - H m + H β := lt_of_lt_of_le (by positivity) hden_lo
  have hnum_nn : 0 ≤ (m - t) * phiCapDeriv m - phiCap m := by
    have hsec := phiCap_sub_le_deriv_mul (by linarith) hzm (by linarith)
    have hdl := phiCapDeriv_monoOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hzm
    have hid : (m - t) * phiCapDeriv m - phiCap m =
        (z - t) * (phiCapDeriv m - phiCapDeriv z) + (phiCapDeriv m * (m - z) - (phiCap m - phiCap z)) := by
      rw [← hTan]; ring
    rw [hid]
    exact add_nonneg (mul_nonneg hzt_pos.le (by linarith)) (by linarith)
  have hχ_nn : 0 ≤ χ := div_nonneg hnum_nn hden_pos.le
  have hnum_ub : (m - t) * phiCapDeriv m - phiCap m ≤ (m - t) * (3 * ξ) := by
    have hq := (phiCap_second_order_bracket (by linarith) hzm (by linarith)).1
    have h1 : (m - t) * phiCapDeriv m - phiCap m ≤ (m - t) * (phiCapDeriv m - phiCapDeriv z) := by
      have hid : (m - t) * phiCapDeriv m - phiCap m =
          (m - t) * (phiCapDeriv m - phiCapDeriv z) - (phiCap m - phiCap z - phiCapDeriv z * (m - z)) := by
        rw [← hTan]; ring
      have hz2_lt1 : z ^ 2 < 1 := by nlinarith [hz_lo, hm_lt_0801]
      have hp2_nn : 0 ≤ phiCapSecondDeriv z := by
        unfold phiCapSecondDeriv; exact div_nonneg zero_le_one (by linarith)
      have hq_nn : 0 ≤ (phiCapSecondDeriv z / 2) * (m - z) ^ 2 :=
        mul_nonneg (div_nonneg hp2_nn (by norm_num)) (sq_nonneg _)
      linarith [hid, hq, hq_nn]
    have hdiff_deriv : phiCapDeriv m - phiCapDeriv z ≤ phiCapSecondDeriv m * ξ := by
      let f : ℝ → ℝ := fun y => phiCapSecondDeriv m * (y - z) - (phiCapDeriv y - phiCapDeriv z)
      have hf_mono : MonotoneOn f (Set.Icc z m) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc z m)
          (f' := fun y => phiCapSecondDeriv m - phiCapSecondDeriv y) ?_ ?_ ?_
        · intro y hy
          have hy_lt : y < 1 := by linarith [hy.2, hm_lt_0801]
          have hd1 := hasDerivAt_linear_sub (phiCapSecondDeriv m) z y
          have hd2 := (hasDerivAt_phiCapDeriv_open (by linarith [hy.1, hz_lo]) hy_lt).sub_const (phiCapDeriv z)
          exact (hd1.fun_sub hd2).continuousAt.continuousWithinAt
        · intro y hy
          have hy' : y ∈ Set.Ioo z m := by simpa [interior_Icc] using hy
          have hy_lt : y < 1 := by linarith [hy'.2, hm_lt_0801]
          have hd1 := hasDerivAt_linear_sub (phiCapSecondDeriv m) z y
          have hd2 := (hasDerivAt_phiCapDeriv_open (by linarith [hy'.1, hz_lo]) hy_lt).sub_const (phiCapDeriv z)
          exact (hd1.fun_sub hd2).hasDerivWithinAt
        · intro y hy
          have hy' : y ∈ Set.Ioo z m := by simpa [interior_Icc] using hy
          unfold phiCapSecondDeriv
          have hm0 : 0 ≤ m := by linarith [hz_lo, hzm]
          have hm2 : m ^ 2 ≤ 0.801 ^ 2 := pow_le_pow_left₀ hm0 hm_lt_0801.le 2
          have h1 : 0 < 1 - m ^ 2 := by linarith
          have hy0 : 0 ≤ y := by linarith [hy'.1, hz_lo]
          have hy2 : y ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hy0 hy'.2.le 2
          have hle : 1 - m ^ 2 ≤ 1 - y ^ 2 := by linarith
          have hdiv := div_le_div_of_nonneg_left zero_le_one h1 hle
          linarith
      have hfz : f z = 0 := by dsimp [f]; ring
      have hle := hf_mono ⟨le_rfl, hzm⟩ ⟨hzm, le_rfl⟩ hzm
      rw [hfz] at hle
      dsimp [f] at hle
      linarith
    have hphi2_m : phiCapSecondDeriv m ≤ 3 := by
      unfold phiCapSecondDeriv
      have hm0 : 0 ≤ m := by linarith [hz_lo, hzm]
      have hm2 : m ^ 2 ≤ 0.801 ^ 2 := pow_le_pow_left₀ hm0 hm_lt_0801.le 2
      have hm2_lt : m ^ 2 < 2 / 3 := by linarith
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h3ξ : phiCapDeriv m - phiCapDeriv z ≤ 3 * ξ :=
      le_trans hdiff_deriv (mul_le_mul_of_nonneg_right hphi2_m hξ_pos.le)
    exact le_trans h1 (mul_le_mul_of_nonneg_left h3ξ hmt_pos.le)
  have hξ_e2 : ξ ≤ 3 * e ^ 2 * β / 4 := by
    have : 3 * d / (4 * β) = 3 * e ^ 2 * β / 4 := by
      rw [hd_eq, show 3 * (e ^ 2 * β ^ 2) / (4 * β) = (3 * e ^ 2 * β / 4) * (β / β) by ring,
        div_self hβ0.ne', mul_one]
    linarith [hξ_ub]
  have hχ_ub : χ ≤ 2 * e ^ 2 := by
    dsimp [χ]
    have h1 : ((m - t) * phiCapDeriv m - phiCap m) / ((m - t) * H' m - H m + H β) ≤
        ((m - t) * (3 * ξ)) / ((m - t) * (4 * β / 3)) :=
      div_le_div₀ (mul_nonneg hmt_pos.le (mul_nonneg (by norm_num) hξ_pos.le)) hnum_ub
        (by positivity) hden_lo
    have heq : ((m - t) * (3 * ξ)) / ((m - t) * (4 * β / 3)) = 9 * ξ / (4 * β) := by
      field_simp [hmt_pos.ne', hβ0.ne']; ring
    have hξ_bound : 9 * ξ / (4 * β) ≤ 2 * e ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith [hξ_e2]
    exact le_trans h1 (le_trans heq.le hξ_bound)
  have hHm_ub : H' m ≤ 2 * m := by
    dsimp [H', qcPilotGainDeriv]
    have hm_nn : 0 ≤ m := by linarith only [hβ0, hz_lo, hzm]
    have hpt : ∀ ω : Ω, dist.prob ω * (2 * V_P ω * min (m * V_P ω) lam) ≤ dist.prob ω * (2 * m) := by
      intro ω
      refine mul_le_mul_of_nonneg_left ?_ (dist.nonneg ω)
      have h1 : min (m * V_P ω) lam ≤ m * V_P ω := min_le_left _ _
      have h2 : 2 * V_P ω * min (m * V_P ω) lam ≤ 2 * V_P ω * (m * V_P ω) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) (hVP ω).1)
      have hvp2 : (V_P ω) ^ 2 ≤ 1 := by
        have hp := pow_le_pow_left₀ (hVP ω).1 (hVP ω).2 2
        rw [one_pow] at hp
        exact hp
      have h3 : 2 * V_P ω * (m * V_P ω) = 2 * m * (V_P ω) ^ 2 := by ring
      have h4 : 2 * m * (V_P ω) ^ 2 ≤ 2 * m * 1 := mul_le_mul_of_nonneg_left hvp2 (by linarith only [hm_nn])
      linarith only [h2, h3, h4]
    have hsum := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hpt ω)
    rw [← Finset.sum_mul, dist.sum_one, one_mul] at hsum
    exact hsum
  have he2_ub : e ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := pow_le_pow_left₀ he_pos.le he_ub 2
  have hα_gt : β < α := by
    have hm_nn : 0 ≤ m := by linarith only [hβ0, hz_lo, hzm]
    have hm_phi : m ≤ phiCapDeriv m := (phiCap_curv_bounds hm_nn (by linarith only [hm_lt_0801])).1
    have hχH_le1 : χ * H' m ≤ χ * (2 * m) := mul_le_mul_of_nonneg_left hHm_ub hχ_nn
    have hχH_le2 : χ * (2 * m) ≤ (2 * e ^ 2) * (2 * m) :=
      mul_le_mul_of_nonneg_right hχ_ub (by linarith only [hm_nn])
    have hid1 : (2 * e ^ 2) * (2 * m) = 4 * e ^ 2 * m := by ring
    have h1 : m - 4 * e ^ 2 * m ≤ α := by dsimp [α]; linarith only [hm_phi, hχH_le1, hχH_le2, hid1]
    have h1m4 : 10 / 11 < 1 - 4 * e ^ 2 := by linarith only [he2_ub]
    have hmz : 11 * β / 10 < m := by linarith only [hz_lo, hzm]
    have hm_ge_b : (11 * β / 10) * (1 - 4 * e ^ 2) ≤ m * (1 - 4 * e ^ 2) :=
      mul_le_mul_of_nonneg_right hmz.le (by linarith only [h1m4])
    have hb_eq : β = (11 * β / 10) * (10 / 11) := by ring
    have hb_lt : (11 * β / 10) * (10 / 11) < (11 * β / 10) * (1 - 4 * e ^ 2) :=
      mul_lt_mul_of_pos_left h1m4 (by linarith only [hβ0])
    have hid2 : m - 4 * e ^ 2 * m = m * (1 - 4 * e ^ 2) := by ring
    linarith only [h1, hm_ge_b, hb_eq, hb_lt, hid2]
  have hread_gap : χ * β ^ 2 < α * (β - t) := by
    have hbt : β / 3 ≤ β - t := by linarith only [ht_ub]
    have h1 : α * (β / 3) ≤ α * (β - t) := mul_le_mul_of_nonneg_left hbt (by linarith only [hβ0, hα_gt])
    have h2 : β * (β / 3) < α * (β / 3) :=
      mul_lt_mul_of_pos_right hα_gt (by linarith only [hβ0])
    have h3 : χ < 1 / 3 := by linarith only [hχ_ub, he2_ub]
    have h4 : χ * β ^ 2 < (1 / 3 : ℝ) * β ^ 2 := mul_lt_mul_of_pos_right h3 (sq_pos_of_pos hβ0)
    have hid1 : (1 / 3 : ℝ) * β ^ 2 = β * (β / 3) := by ring
    linarith only [h1, h2, h4, hid1]
  have hvw_lo : 1 - 2 * e ^ 2 ≤ v / qcW := by
    dsimp [v, C]
    have hvw_eq : qcW * (z - t) / (m - t) / qcW = (z - t) / (m - t) := by
      field_simp [hW_pos.ne']
    rw [hvw_eq, le_div_iff₀ hmt_pos]
    have he2_nn : 0 ≤ e ^ 2 := sq_nonneg e
    have hξ_zt : ξ ≤ 2 * e ^ 2 * (z - t) := by
      have h34 : (3 / 4 : ℝ) * e ^ 2 * β ≤ 2 * e ^ 2 * (13 * β / 30) := by
        have hm := mul_le_mul_of_nonneg_right (by norm_num : (3 / 4 : ℝ) ≤ 2 * (13 / 30)) (mul_nonneg he2_nn hβ0.le)
        have hid_l : (3 / 4 : ℝ) * e ^ 2 * β = (3 / 4 : ℝ) * (e ^ 2 * β) := by ring
        have hid_r : (2 * (13 / 30 : ℝ)) * (e ^ 2 * β) = 2 * e ^ 2 * (13 * β / 30) := by ring
        linarith only [hm, hid_l, hid_r]
      have h13 : 2 * e ^ 2 * (13 * β / 30) ≤ 2 * e ^ 2 * (z - t) :=
        mul_le_mul_of_nonneg_left hzt_13 (by linarith only [he2_nn])
      linarith only [hξ_e2, h34, h13]
    have h2eξ_nn : 0 ≤ 2 * e ^ 2 * ξ := mul_nonneg (by linarith only [he2_nn]) hξ_pos.le
    have h2 : (1 - 2 * e ^ 2) * (m - t) = (z - t) - 2 * e ^ 2 * (z - t) + ξ - 2 * e ^ 2 * ξ := by
      dsimp [ξ]; ring
    linarith only [hξ_zt, h2eξ_nn, h2]
  have hvw_hi : v / qcW ≤ 1 := by
    dsimp [v, C]
    have hvw_eq : qcW * (z - t) / (m - t) / qcW = (z - t) / (m - t) := by
      field_simp [hW_pos.ne']
    rw [hvw_eq, div_le_one hmt_pos]
    linarith
  have hm_nn : 0 ≤ m := by linarith only [hβ0, hz_lo, hzm]
  have hz_nn : 0 ≤ z := by linarith only [hβ0, hz_lo]
  have hm2 : m ^ 2 ≤ (0.801 : ℝ) ^ 2 := pow_le_pow_left₀ hm_nn hm_lt_0801.le 2
  have hz2 : z ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hz_nn hzm 2
  have h1mm : 0 < 1 - m ^ 2 := by linarith only [hm2]
  have h1mz : 0 < 1 - z ^ 2 := by linarith only [hz2, h1mm]
  have hphi2_ratio : phiCapSecondDeriv m / phiCapSecondDeriv z ≤ 1 + 3 * e ^ 2 := by
    unfold phiCapSecondDeriv
    have hdiv_eq : (1 / (1 - m ^ 2)) / (1 / (1 - z ^ 2)) = (1 - z ^ 2) / (1 - m ^ 2) := by
      field_simp [h1mz.ne', h1mm.ne']
    rw [hdiv_eq, div_le_iff₀ h1mm]
    have hm_ub_2m : m + z ≤ 2 * (0.801 : ℝ) := by linarith only [hzm, hm_lt_0801]
    have hβ_le_073 : β ≤ 0.73 := by linarith only [hz_lo, hzm, hm_lt_0801]
    have hξ_bound : ξ ≤ 3 * (0.73 : ℝ) / 4 * e ^ 2 := by
      have h3e2_nn : 0 ≤ (3 : ℝ) * e ^ 2 := mul_nonneg (by norm_num) (sq_nonneg e)
      have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hβ_le_073 h3e2_nn) (by norm_num : (0 : ℝ) ≤ 4)
      have hid3 : 3 * e ^ 2 * (0.73 : ℝ) / 4 = 3 * (0.73 : ℝ) / 4 * e ^ 2 := by ring
      linarith only [hξ_e2, hm, hid3]
    have hmzξ : (m + z) * ξ ≤ (2 * (0.801 : ℝ)) * (3 * (0.73 : ℝ) / 4 * e ^ 2) :=
      mul_le_mul hm_ub_2m hξ_bound hξ_pos.le (by norm_num)
    have hcoef : (2 * (0.801 : ℝ)) * (3 * (0.73 : ℝ) / 4 * e ^ 2) ≤ 3 * (1 - (0.801 : ℝ) ^ 2) * e ^ 2 := by
      have he2_nn : 0 ≤ e ^ 2 := sq_nonneg e
      have hnum := mul_le_mul_of_nonneg_right
        (by norm_num : (2 * (0.801 : ℝ)) * (3 * (0.73 : ℝ) / 4) ≤ 3 * (1 - (0.801 : ℝ) ^ 2)) he2_nn
      have hid1 : ((2 * (0.801 : ℝ)) * (3 * (0.73 : ℝ) / 4)) * e ^ 2 =
          (2 * (0.801 : ℝ)) * (3 * (0.73 : ℝ) / 4 * e ^ 2) := by ring
      linarith only [hnum, hid1]
    have h3em : 3 * (1 - (0.801 : ℝ) ^ 2) * e ^ 2 ≤ 3 * (1 - m ^ 2) * e ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right
        (by linarith only [hm2] : 3 * (1 - (0.801 : ℝ) ^ 2) ≤ 3 * (1 - m ^ 2)) (sq_nonneg e)
      linarith only [hm]
    have hid_l : m ^ 2 - z ^ 2 = (m + z) * ξ := by dsimp [ξ]; ring
    have hid_r : (1 + 3 * e ^ 2) * (1 - m ^ 2) = (1 - m ^ 2) + 3 * (1 - m ^ 2) * e ^ 2 := by ring
    linarith only [hmzξ, hcoef, h3em, hid_l, hid_r]
  have htb := phiCap_second_order_bracket hz_nn hzm (by linarith only [hm_lt_0801])
  have hphi2_z_pos : 0 < phiCapSecondDeriv z := by
    unfold phiCapSecondDeriv; exact div_pos zero_lt_one h1mz
  have hmain_pos : 0 < main := by
    dsimp [main]
    exact div_pos (mul_pos (mul_pos hW_pos hphi2_z_pos) (sq_pos_of_pos hd_pos))
      (mul_pos (by norm_num) (sq_pos_of_pos hD_pos))
  have hid_main_lo : (v / qcW) * (ξ * D / d) ^ 2 ≤ R_add / main := by
    have hlo1 : v * (phiCapSecondDeriv z / 2) * ξ ^ 2 ≤ R_add := by
      dsimp [R_add]
      have hv_nn : 0 ≤ v := div_nonneg hC_pos.le hmt_pos.le
      have hm := mul_le_mul_of_nonneg_left htb.1 hv_nn
      have hid : v * (phiCapSecondDeriv z / 2) * ξ ^ 2 = v * (phiCapSecondDeriv z / 2 * ξ ^ 2) := by ring
      linarith only [hm, hid]
    have hdiv := div_le_div_of_nonneg_right hlo1 hmain_pos.le
    have heq : (v * (phiCapSecondDeriv z / 2) * ξ ^ 2) / main = (v / qcW) * (ξ * D / d) ^ 2 := by
      dsimp [main]; field_simp [hW_pos.ne', hphi2_z_pos.ne', hd_pos.ne', hD_pos.ne']
    linarith only [hdiv, heq]
  have hid_main_hi : R_add / main ≤ (v / qcW) * (phiCapSecondDeriv m / phiCapSecondDeriv z) * (ξ * D / d) ^ 2 := by
    have hhi1 : R_add ≤ v * (phiCapSecondDeriv m / 2) * ξ ^ 2 := by
      dsimp [R_add]
      have hv_nn : 0 ≤ v := div_nonneg hC_pos.le hmt_pos.le
      have hm := mul_le_mul_of_nonneg_left htb.2 hv_nn
      have hid : v * (phiCapSecondDeriv m / 2) * ξ ^ 2 = v * (phiCapSecondDeriv m / 2 * ξ ^ 2) := by ring
      linarith only [hm, hid]
    have hdiv := div_le_div_of_nonneg_right hhi1 hmain_pos.le
    have heq : (v * (phiCapSecondDeriv m / 2) * ξ ^ 2) / main =
        (v / qcW) * (phiCapSecondDeriv m / phiCapSecondDeriv z) * (ξ * D / d) ^ 2 := by
      dsimp [main]; field_simp [hW_pos.ne', hphi2_z_pos.ne', hd_pos.ne', hD_pos.ne']
    linarith only [hdiv, heq]
  have h1e4 : 1 - e / 4 ≤ (v / qcW) * (ξ * D / d) ^ 2 := by
    have hsq : (1 - e / 16) ^ 2 ≤ (ξ * D / d) ^ 2 := pow_le_pow_left₀ (by linarith only [he_ub]) hbracket_lo 2
    have hprod : (1 - 2 * e ^ 2) * (1 - e / 16) ^ 2 ≤ (v / qcW) * (ξ * D / d) ^ 2 :=
      mul_le_mul hvw_lo hsq (sq_nonneg _) (by linarith only [hvw_lo, he2_ub])
    have he3_le_e : e ^ 3 ≤ e := by
      rw [pow_succ]; exact mul_le_of_le_one_left he_pos.le (by linarith only [he2_ub])
    have he2_nn : 0 ≤ e ^ 2 := sq_nonneg e
    have hpoly : 1 - e / 4 ≤ (1 - 2 * e ^ 2) * (1 - e / 16) ^ 2 := by
      have h2 : 2 * e + 1 / 128 * e ^ 3 ≤ 1 / 8 + 1 / 256 * e + 1 / 4 * e ^ 2 := by
        linarith only [he_ub, he3_le_e, he2_nn, he_pos]
      have h1 := mul_nonneg he_pos.le (by linarith only [h2] :
        0 ≤ 1 / 8 - 2 * e + 1 / 256 * e + 1 / 4 * e ^ 2 - 1 / 128 * e ^ 3)
      have hid : (1 - 2 * e ^ 2) * (1 - e / 16) ^ 2 - (1 - e / 4) =
          e * (1 / 8 - 2 * e + 1 / 256 * e + 1 / 4 * e ^ 2 - 1 / 128 * e ^ 3) := by ring
      linarith only [h1, hid]
    linarith only [hprod, hpoly]
  have h19e : (v / qcW) * (phiCapSecondDeriv m / phiCapSecondDeriv z) * (ξ * D / d) ^ 2 ≤ 1 + 9 * e := by
    have hξDd_nn : 0 ≤ ξ * D / d := div_nonneg (mul_nonneg hξ_pos.le hD_pos.le) hd_pos.le
    have hsq : (ξ * D / d) ^ 2 ≤ (1 + 4 * e) ^ 2 := pow_le_pow_left₀ hξDd_nn hbracket_hi 2
    have hprod1 : (v / qcW) * (phiCapSecondDeriv m / phiCapSecondDeriv z) ≤ 1 + 3 * e ^ 2 := by
      have hp2_nn : 0 ≤ phiCapSecondDeriv m / phiCapSecondDeriv z :=
        div_nonneg (by unfold phiCapSecondDeriv; exact div_nonneg zero_le_one h1mm.le) hphi2_z_pos.le
      have h1 : (v / qcW) * (phiCapSecondDeriv m / phiCapSecondDeriv z) ≤ 1 * (1 + 3 * e ^ 2) :=
        mul_le_mul hvw_hi hphi2_ratio hp2_nn zero_le_one
      linarith only [h1]
    have hprod2 : (v / qcW) * (phiCapSecondDeriv m / phiCapSecondDeriv z) * (ξ * D / d) ^ 2 ≤
        (1 + 3 * e ^ 2) * (1 + 4 * e) ^ 2 :=
      mul_le_mul hprod1 hsq (sq_nonneg _) (by linarith only [sq_nonneg e])
    have he3_le_e2 : e ^ 3 ≤ e ^ 2 := by
      rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg e) (by linarith only [he_ub])
    have hpoly : (1 + 3 * e ^ 2) * (1 + 4 * e) ^ 2 ≤ 1 + 9 * e := by
      have h1 : 19 * e + 24 * e ^ 2 + 48 * e ^ 3 ≤ 1 := by linarith only [he_ub, he2_ub, he3_le_e2]
      have h2 := mul_nonneg he_pos.le (by linarith only [h1] : 0 ≤ 1 - (19 * e + 24 * e ^ 2 + 48 * e ^ 3))
      have hid : 1 + 9 * e - (1 + 3 * e ^ 2) * (1 + 4 * e) ^ 2 =
          e * (1 - (19 * e + 24 * e ^ 2 + 48 * e ^ 3)) := by ring
      linarith only [h2, hid]
    linarith only [hprod2, hpoly]
  exact ⟨hχ_nn, hχ_ub, hα_gt, hread_gap, le_trans h1e4 hid_main_lo, le_trans hid_main_hi h19e⟩

/-- **QC4a**: Exact uniform ratio bracket `1 - e/4 ≤ R_add / (w Φ''(z) d^2 / (2 D_*^2)) ≤ 1 + 9 e`
for `0 < e = √d / β ≤ 1/64`, valid across both `(3/5, 2/5)` and vanishing-`β` contact regimes
and arbitrary discrete posterior amplitude `V_P ∈ [0, 1]`. -/
theorem qc4a_uniform_ratio_bracket
    {Ω : Type*} [Fintype Ω] (dist : FinDist Ω)
    (V_P : Ω → ℝ) (hVP : ∀ ω, V_P ω ∈ Set.Icc (0 : ℝ) 1)
    (β t z lam η : ℝ)
    (hβ0 : 0 < β) (hβ_ub : β ≤ 3 / 5) (ht0 : 0 < t) (ht_ub : t ≤ 2 * β / 3)
    (hz_lo : 11 * β / 10 < z) (hz_hi : z < 4 * β / 3) (hzt_13 : 13 * β / 30 ≤ z - t)
    (hD_lo : 7 * β / 5 < qcDStar β t z) (hD_hi : qcDStar β t z ≤ 2 * β)
    (hTan : (z - t) * phiCapDeriv z = phiCap z)
    (hη0 : 0 ≤ η)
    (he_pos : 0 < Real.sqrt ((η + (β ^ 2 + qcW * (z ^ 2 - β ^ 2)) *
        (1 - ∑ ω, dist.prob ω * (V_P ω) ^ 2)) / qcW + (max 0 (z - lam)) ^ 2) / β)
    (he_ub : Real.sqrt ((η + (β ^ 2 + qcW * (z ^ 2 - β ^ 2)) *
        (1 - ∑ ω, dist.prob ω * (V_P ω) ^ 2)) / qcW + (max 0 (z - lam)) ^ 2) / β ≤ 1 / 64) :
    let Δ : ℝ := 1 - ∑ ω, dist.prob ω * (V_P ω) ^ 2
    let u : ℝ := β ^ 2 + qcW * (z ^ 2 - β ^ 2)
    let C : ℝ := qcW * (z - t)
    let d : ℝ := (η + u * Δ) / qcW + (max 0 (z - lam)) ^ 2
    let e : ℝ := Real.sqrt d / β
    let D : ℝ := qcDStar β t z
    let H := qcPilotGain dist lam V_P
    let H' := qcPilotGainDeriv dist lam V_P
    let A' : ℝ := (u + η - H β) / C
    β < lam ∧
    Δ ≤ qcW * e ^ 2 ∧
    ∃ m ∈ Set.Icc z (z + 3 * d / (4 * β)),
      H m - H β = A' * (m - t) ∧
      m < 0.801 ∧
      1 - e / 16 ≤ (m - z) * D / d ∧ (m - z) * D / d ≤ 1 + 4 * e ∧
      let v : ℝ := C / (m - t)
      let χ : ℝ := ((m - t) * phiCapDeriv m - phiCap m) / ((m - t) * H' m - H m + H β)
      let α : ℝ := phiCapDeriv m - χ * H' m
      let R_add : ℝ := v * (phiCap m - phiCap z - phiCapDeriv z * (m - z))
      let main : ℝ := qcW * phiCapSecondDeriv z * d ^ 2 / (2 * D ^ 2)
      0 ≤ χ ∧ χ ≤ 2 * e ^ 2 ∧ β < α ∧ χ * β ^ 2 < α * (β - t) ∧
      1 - e / 4 ≤ R_add / main ∧ R_add / main ≤ 1 + 9 * e := by
  intro Δ u C d e D H H' A'
  obtain ⟨hd_pos, hd_eq, _hΔ_nn, hΔ_ub, hβ_lam, _hH_beta, hd₀_lo, hd₀_le,
    hA_lo, _hA_hi, hslope_diff, hD_slope, hHz_sub_eq⟩ :=
    qc4a_d0_slope_bounds dist V_P hVP β t z lam η hβ0 ht0 hz_lo hz_hi hzt_13 hD_lo hη0 he_pos he_ub
  obtain ⟨m, hm_mem, hm_root, hm_lt_0801, hξ_pos, hbracket_lo, hbracket_hi, hHz_Hm⟩ :=
    qc4a_root_bracket dist V_P hVP β t z lam A' d e _ hβ0 hβ_ub ht0 (by linarith) hz_hi hD_lo
      (by linarith [hβ0, hβ_lam]) he_pos he_ub hd_pos hd_eq hd₀_lo hd₀_le hA_lo hslope_diff hD_slope hHz_sub_eq
  refine ⟨hβ_lam, hΔ_ub, m, hm_mem, hm_root, hm_lt_0801, hbracket_lo, hbracket_hi, ?_⟩
  intro v χ α R_add main
  exact qc4a_ratio_and_dual dist V_P hVP β t z lam m A' d e hβ0 ht0 ht_ub hz_lo hzt_13 hD_lo hD_hi
    hTan he_pos he_ub hd_pos hd_eq hm_mem.1 hξ_pos (by linarith [hm_mem.2]) hm_lt_0801
    hm_root hslope_diff hHz_Hm hbracket_lo hbracket_hi

end TangentContactAndQuartic

/-! ## Section 2: Uniform Joint Quartic Law, Half-Energy Separation & Maximal Gap (`QC3`–`QC5`) -/

section JointQuarticLawAndSchedulingGap

/-- **QC3a**: Tangent-contact panel non-completion charge (`χ = 0` specialization of `FI2a`):
for both `(3/5, 2/5)` and small-`β` tangent contacts, `Φ(m) - R_0 - Φ'(z) (a' - x) ≥ (1/32)(m - z 1_{A_c^c})^2`
across all `m ∈ [0, 1]`, yielding `E_2 / 32 + Φ'(z) a_+ + L_+ / (2n) ≤ s`. -/
theorem qc3a_panel_noncompletion_quartic
    (β t z : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (_ht0 : 0 < t)
    (hz_lo : 11 * β / 10 < z) (hz_ub : z ≤ 4 * β / 3) (hz1 : z < 1)
    (ht_ub : t ≤ 2 * β / 3)
    (hTan : (z - t) * phiCapDeriv z = phiCap z) :
    let R_0 : ℝ := qcW * phiCap z
    let x : ℝ := t + qcW * (z - t)
    (∀ (Ac : Bool) (m : ℝ), m ∈ Set.Icc (0 : ℝ) 1 →
      let a' : ℝ := if Ac = false then m else t + max 0 (m - β)
      (1 / 32 : ℝ) * (m - if Ac = false then z else 0) ^ 2 ≤
        phiCap m - R_0 - phiCapDeriv z * (a' - x)) ∧
    (∀ {Ω : Type*} [Fintype Ω] (dist : FinDist Ω) (Ac : Ω → Bool) (m : Ω → ℝ)
      (r r_pair n L_plus : ℝ),
      0 < n → (∀ ω, m ω ∈ Set.Icc (0 : ℝ) 1) →
      (∑ ω, dist.prob ω * phiCap (m ω) + L_plus / (2 * n) ≤ r - r_pair) →
      let E_2 : ℝ := ∑ ω, dist.prob ω * (m ω - if Ac ω = false then z else 0) ^ 2
      let a_plus : ℝ := (∑ ω, dist.prob ω * (if Ac ω = false then m ω else t + max 0 (m ω - β))) - x
      E_2 / 32 + phiCapDeriv z * a_plus + L_plus / (2 * n) ≤ r - r_pair - R_0) := by
  intro R_0 x
  have hR0_eq : R_0 - phiCapDeriv z * x = -phiCapDeriv z * t := by
    dsimp [R_0, x]
    rw [← hTan]
    ring
  have hstop_eq : ∀ m : ℝ, phiCap z + phiCapDeriv z * (m - z) = R_0 + phiCapDeriv z * (m - x) := by
    intro m
    dsimp [R_0, x]
    rw [← hTan]
    ring
  have hpt : ∀ (Ac : Bool) (m : ℝ), m ∈ Set.Icc (0 : ℝ) 1 →
      (1 / 32 : ℝ) * (m - if Ac = false then z else 0) ^ 2 ≤
        phiCap m - R_0 - phiCapDeriv z * ((if Ac = false then m else t + max 0 (m - β)) - x) := by
    intro Ac m hm
    have hm0 : 0 ≤ m := hm.1
    have hm1 : m ≤ 1 := hm.2
    have hstop : (1 / 2 : ℝ) * (m - z) ^ 2 ≤ phiCap m - R_0 - phiCapDeriv z * (m - x) := by
      have hid := hstop_eq m
      have hlow : phiCap z + phiCapDeriv z * (m - z) + (1 / 2 : ℝ) * (m - z) ^ 2 ≤ phiCap m := by
        have h1 : 0 ≤ z := by linarith
        have hb : (1 / 2 : ℝ) * (m - z) ^ 2 ≤
            phiCap m - phiCap z - phiCapDeriv z * (m - z) := by
          by_cases hzm : z ≤ m
          · by_cases hm1_lt : m < 1
            · have hb2 := (phiCap_second_order_bracket h1 hzm hm1_lt).1
              have hphi2 : 1 ≤ phiCapSecondDeriv z := by
                unfold phiCapSecondDeriv
                have hden_pos : 0 < 1 - z ^ 2 := by nlinarith
                rw [le_div_iff₀ hden_pos]
                nlinarith
              nlinarith [sq_nonneg (m - z)]
            · have hm_eq1 : m = 1 := le_antisymm hm1 (le_of_not_gt hm1_lt)
              have hlim : ∀ y : ℝ, z ≤ y → y < 1 →
                  phiCap z + phiCapDeriv z * (y - z) + (1 / 2 : ℝ) * (y - z) ^ 2 ≤ phiCap y := by
                intro y hzy hy1
                have hb2 := (phiCap_second_order_bracket h1 hzy hy1).1
                have hphi2 : 1 ≤ phiCapSecondDeriv z := by
                  unfold phiCapSecondDeriv
                  have hden_pos : 0 < 1 - z ^ 2 := by nlinarith
                  rw [le_div_iff₀ hden_pos]
                  nlinarith
                nlinarith [sq_nonneg (y - z)]
              have hcont : ContinuousOn phiCap (Set.Icc z 1) := by
                have hcomp : phiCap = fun y : ℝ => Real.log 2 - binEnt ((1 + y) / 2) := rfl
                rw [hcomp]
                refine continuousOn_const.sub ?_
                have hbin_eq : binEnt = fun p : ℝ => -(p * Real.log p) + -((1 - p) * Real.log (1 - p)) := by
                  ext p; unfold binEnt; ring
                have hbin : ContinuousOn binEnt (Set.Icc 0 1) := by
                  rw [hbin_eq]
                  exact ((Real.continuous_mul_log.neg).add
                    ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).neg)).continuousOn
                refine hbin.comp ((continuous_const.add continuous_id).div_const 2).continuousOn ?_
                intro y hy
                exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
              have hle_seq : ∀ k : ℕ, phiCap z + phiCapDeriv z * ((1 - (1 - z) / (k + 2 : ℝ)) - z) +
                  (1 / 2 : ℝ) * ((1 - (1 - z) / (k + 2 : ℝ)) - z) ^ 2 ≤
                  phiCap (1 - (1 - z) / (k + 2 : ℝ)) := by
                intro k
                have hk_pos : (0 : ℝ) < (k + 2 : ℝ) := by positivity
                have hzy : z ≤ 1 - (1 - z) / (k + 2 : ℝ) := by
                  have : (1 - z) / (k + 2 : ℝ) ≤ 1 - z := div_le_self (by linarith) (by linarith)
                  linarith
                have hy1 : 1 - (1 - z) / (k + 2 : ℝ) < 1 := by
                  have : 0 < (1 - z) / (k + 2 : ℝ) := div_pos (by linarith) hk_pos
                  linarith
                exact hlim _ hzy hy1
              have hten : Filter.Tendsto (fun k : ℕ => 1 - (1 - z) / ((k : ℝ) + 2)) Filter.atTop (nhdsWithin 1 (Set.Icc z 1)) := by
                rw [tendsto_nhdsWithin_iff]
                constructor
                · have hdiv0 : Filter.Tendsto (fun k : ℕ => (1 - z) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
                    tendsto_const_nhds.div_atTop
                      (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
                  simpa using tendsto_const_nhds.sub hdiv0
                · filter_upwards with k
                  have hk_pos : (0 : ℝ) < (k + 2 : ℝ) := by positivity
                  exact ⟨by have : (1 - z) / ((k : ℝ) + 2) ≤ 1 - z := div_le_self (by linarith) (by linarith); linarith,
                         by have : 0 < (1 - z) / ((k : ℝ) + 2) := div_pos (by linarith) hk_pos; linarith⟩
              have hphi_ten : Filter.Tendsto (fun k : ℕ => phiCap (1 - (1 - z) / ((k : ℝ) + 2))) Filter.atTop (nhds (phiCap 1)) :=
                (hcont 1 ⟨hz1.le, le_rfl⟩).tendsto.comp hten
              have hlhs_ten : Filter.Tendsto (fun k : ℕ => phiCap z + phiCapDeriv z * ((1 - (1 - z) / ((k : ℝ) + 2)) - z) +
                  (1 / 2 : ℝ) * ((1 - (1 - z) / ((k : ℝ) + 2)) - z) ^ 2) Filter.atTop
                  (nhds (phiCap z + phiCapDeriv z * (1 - z) + (1 / 2 : ℝ) * (1 - z) ^ 2)) := by
                have hdiv0 : Filter.Tendsto (fun k : ℕ => (1 - z) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
                  tendsto_const_nhds.div_atTop
                    (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
                have hseq : Filter.Tendsto (fun k : ℕ => 1 - (1 - z) / ((k : ℝ) + 2)) Filter.atTop (nhds 1) := by
                  simpa using tendsto_const_nhds.sub hdiv0
                exact ((tendsto_const_nhds.add (tendsto_const_nhds.mul (hseq.sub tendsto_const_nhds))).add
                  (tendsto_const_nhds.mul ((hseq.sub tendsto_const_nhds).pow 2)))
              rw [hm_eq1]
              have hlow1 := le_of_tendsto_of_tendsto hlhs_ten hphi_ten (Filter.Eventually.of_forall hle_seq)
              linarith
          · have hmz : m < z := lt_of_not_ge hzm
            let g : ℝ → ℝ := fun y => phiCap y - phiCap z - phiCapDeriv z * (y - z) - (1 / 2 : ℝ) * (y - z) ^ 2
            have hg_anti : AntitoneOn g (Set.Icc m z) := by
              refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc m z)
                (f' := fun y => phiCapDeriv y - phiCapDeriv z - (y - z)) ?_ ?_ ?_
              · intro y hy
                have hy_lt : y < 1 := lt_of_le_of_lt hy.2 hz1
                have hd1 := (hasDerivAt_phiCap (by linarith [hy.1]) hy_lt).sub_const (phiCap z)
                have hd2 := hasDerivAt_linear_sub (phiCapDeriv z) z y
                have hd3 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * (t - z) ^ 2) (y - z) y :=
                  ((hasDerivAt_sub_sq z y).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
                exact ((hd1.fun_sub hd2).fun_sub hd3).continuousAt.continuousWithinAt
              · intro y hy
                have hy' : y ∈ Set.Ioo m z := by simpa [interior_Icc] using hy
                have hy_lt : y < 1 := lt_trans hy'.2 hz1
                have hd1 := (hasDerivAt_phiCap (by linarith [hy'.1]) hy_lt).sub_const (phiCap z)
                have hd2 := hasDerivAt_linear_sub (phiCapDeriv z) z y
                have hd3 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * (t - z) ^ 2) (y - z) y :=
                  ((hasDerivAt_sub_sq z y).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
                exact ((hd1.fun_sub hd2).fun_sub hd3).hasDerivWithinAt
              · intro y hy
                have hy' : y ∈ Set.Ioo m z := by simpa [interior_Icc] using hy
                let q : ℝ → ℝ := fun s => phiCapDeriv s - s
                have hq_mono : MonotoneOn q (Set.Icc y z) := by
                  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc y z)
                    (f' := fun s => phiCapSecondDeriv s - 1) ?_ ?_ ?_
                  · intro s hs
                    exact ((hasDerivAt_phiCapDeriv_open (by linarith [hs.1, hy'.1])
                      (lt_of_le_of_lt hs.2 hz1)).fun_sub (hasDerivAt_id' s)).continuousAt.continuousWithinAt
                  · intro s hs
                    have hs' : s ∈ Set.Ioo y z := by simpa [interior_Icc] using hs
                    exact ((hasDerivAt_phiCapDeriv_open (by linarith [hs'.1, hy'.1])
                      (lt_trans hs'.2 hz1)).fun_sub (hasDerivAt_id' s)).hasDerivWithinAt
                  · intro s hs
                    have hs' : s ∈ Set.Ioo y z := by simpa [interior_Icc] using hs
                    have hs_lt : s < 1 := lt_trans hs'.2 hz1
                    have hpos : 0 < 1 - s ^ 2 := by nlinarith [hs'.1, hy'.1, hs_lt]
                    unfold phiCapSecondDeriv
                    have hsub : 1 / (1 - s ^ 2) - 1 = s ^ 2 / (1 - s ^ 2) := by
                      field_simp [hpos.ne']; ring
                    rw [hsub]; positivity
                have hq_le := hq_mono ⟨le_rfl, hy'.2.le⟩ ⟨hy'.2.le, le_rfl⟩ hy'.2.le
                dsimp [q] at hq_le
                linarith
            have hgz : g z = 0 := by dsimp [g]; ring
            have hle := hg_anti ⟨le_rfl, hmz.le⟩ ⟨hmz.le, le_rfl⟩ hmz.le
            rw [hgz] at hle
            dsimp [g] at hle
            linarith
        linarith
      linarith
    cases Ac
    · change (1 / 32 : ℝ) * (m - z) ^ 2 ≤ phiCap m - R_0 - phiCapDeriv z * (m - x)
      linarith [sq_nonneg (m - z)]
    · change (1 / 32 : ℝ) * (m - 0) ^ 2 ≤
        phiCap m - R_0 - phiCapDeriv z * (t + max 0 (m - β) - x)
      rw [sub_zero]
      have hderiv_ge : z ≤ phiCapDeriv z := (phiCap_curv_bounds (by linarith) hz1).1
      have hsurplus : β ^ 2 / 3 ≤ phiCapDeriv z * (β - t) := by
        have hbt : β / 3 ≤ β - t := by linarith
        nlinarith [mul_le_mul hderiv_ge hbt (by linarith) (by linarith)]
      by_cases hmβ : m ≤ β
      · have hmax0 : max 0 (m - β) = 0 := max_eq_left (sub_nonpos.mpr hmβ)
        rw [hmax0, add_zero]
        have hid : phiCap m - R_0 - phiCapDeriv z * (t - x) = phiCap m := by
          linarith [hR0_eq]
        rw [hid]
        have hm2 := phiCap_ge_sq_div_two (by linarith) hm1
        linarith [sq_nonneg m]
      · have hm_gt : β < m := lt_of_not_ge hmβ
        have hmax : max 0 (m - β) = m - β := max_eq_right (sub_nonneg.mpr hm_gt.le)
        rw [hmax]
        have hid : phiCap m - R_0 - phiCapDeriv z * (t + (m - β) - x) =
            (phiCap m - R_0 - phiCapDeriv z * (m - x)) + phiCapDeriv z * (β - t) := by ring
        rw [hid]
        have hm_sq : m ^ 2 ≤ 2 * (m - z) ^ 2 + 2 * z ^ 2 := by
          have h1 : 0 ≤ (m - 2 * z) ^ 2 := sq_nonneg _; linarith
        have hz_sq : z ^ 2 / 16 ≤ β ^ 2 / 3 := by nlinarith [hz_ub]
        nlinarith [sq_nonneg (m - z)]
  refine ⟨hpt, fun {Ω} _ dist Ac m r r_pair n L_plus _hn hm hr => ?_⟩
  intro E_2 a_plus
  have hsum := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hpt (Ac ω) (m ω) (hm ω)) (dist.nonneg ω))
  have hlhs : ∑ ω : Ω, dist.prob ω * ((1 / 32 : ℝ) * (m ω - if Ac ω = false then z else 0) ^ 2) =
      E_2 / 32 := by
    symm; dsimp [E_2]; rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun ω _ => by ring)
  have hrhs : ∑ ω : Ω, dist.prob ω * (phiCap (m ω) - R_0 - phiCapDeriv z *
        ((if Ac ω = false then m ω else t + max 0 (m ω - β)) - x)) =
      (∑ ω, dist.prob ω * phiCap (m ω)) - R_0 - phiCapDeriv z * a_plus := by
    have hsplit : ∀ ω : Ω, dist.prob ω * (phiCap (m ω) - R_0 - phiCapDeriv z *
          ((if Ac ω = false then m ω else t + max 0 (m ω - β)) - x)) =
        dist.prob ω * phiCap (m ω) - R_0 * dist.prob ω -
          phiCapDeriv z * (dist.prob ω * (if Ac ω = false then m ω else t + max 0 (m ω - β)) - x * dist.prob ω) :=
      fun ω => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    simp_rw [← Finset.mul_sum]
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, dist.sum_one, mul_one]
    dsimp [a_plus]
  linarith

/-- **QC3b**: Contact `√s` reliability & squared-excess bounds without linear `χ`:
`|(v - w)(z - t) - a_+| ≤ √E_2`, `0 ≤ g_+ ≤ 2 z √E_2 + E_2 + 2 z (z - t) |v - w|`,
and `v (z - λ)_+^2 ≤ 2 E_2 + 2 g_+`. -/
theorem qc3b_sqrt_s_contact_bound
    {Ω : Type*} [Fintype Ω] (dist : FinDist Ω)
    (Ac : Ω → Bool) (m : Ω → ℝ) (hm : ∀ ω, m ω ∈ Set.Icc (0 : ℝ) 1)
    (β t z w x u lam : ℝ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (_ht0 : 0 ≤ t) (_htβ : t < β) (hβz : β < z) (_hz1 : z ≤ 1)
    (hx_eq : x = t + w * (z - t)) (hu_eq : u = β ^ 2 + w * (z ^ 2 - β ^ 2)) :
    let v : ℝ := ∑ ω : Ω with Ac ω = false, dist.prob ω
    let E_2 : ℝ := ∑ ω, dist.prob ω * (m ω - if Ac ω = false then z else 0) ^ 2
    let a_plus : ℝ := (∑ ω, dist.prob ω * (if Ac ω = false then m ω else t + max 0 (m ω - β))) - x
    let g_plus : ℝ := (∑ ω, dist.prob ω * (if Ac ω = false then (m ω) ^ 2 else
        (β ^ 2 + (1 - β ^ 2) ^ 2 * (m ω) ^ 2 / (1 - β ^ 2 * (m ω) ^ 2)))) - u
    (a_plus - (v - w) * (z - t) ≤ Real.sqrt E_2) ∧
    (-(Real.sqrt E_2) ≤ (∑ ω, dist.prob ω * (m ω - if Ac ω = false then z else 0))) ∧
    (|∑ ω, dist.prob ω * (m ω - if Ac ω = false then z else 0)| ≤ Real.sqrt E_2) ∧
    g_plus ≤ (v - w) * (z ^ 2 - β ^ 2) + 2 * z * Real.sqrt E_2 + E_2 ∧
    v * (max 0 (z - lam)) ^ 2 ≤ 2 * E_2 + 2 * ∑ ω, dist.prob ω * ((max 0 ((if Ac ω = false then m ω else 0) - lam)) ^ 2) := by
  intro v E_2 a_plus g_plus
  set diff : Ω → ℝ := fun ω => m ω - if Ac ω = false then z else 0
  have hdiff_cs : |∑ ω, dist.prob ω * diff ω| ≤ Real.sqrt E_2 := by
    have hcs := finDist_cs dist diff (fun _ => 1)
    simp_rw [mul_one, one_pow, mul_one] at hcs
    rw [dist.sum_one, mul_one] at hcs
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hcs
  have hdiff_lo : -(Real.sqrt E_2) ≤ ∑ ω, dist.prob ω * diff ω := (abs_le.mp hdiff_cs).1
  have hdiff_hi : ∑ ω, dist.prob ω * diff ω ≤ Real.sqrt E_2 := (abs_le.mp hdiff_cs).2
  have ha_le : a_plus - (v - w) * (z - t) ≤ Real.sqrt E_2 := by
    have hpt : ∀ ω : Ω,
        dist.prob ω * (if Ac ω = false then m ω else t + max 0 (m ω - β)) ≤
          dist.prob ω * ((if Ac ω = false then z else t) + max 0 (diff ω)) := by
      intro ω
      refine mul_le_mul_of_nonneg_left ?_ (dist.nonneg ω)
      dsimp only [diff]
      split_ifs
      · have h1 : m ω = z + (m ω - z) := by ring
        linarith [le_max_right (0 : ℝ) (m ω - z)]
      · rw [sub_zero]
        have hm0 := (hm ω).1
        have h1 : max 0 (m ω - β) ≤ max 0 (m ω) := max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _))
        linarith
    have hs := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hpt ω)
    have hsplit : ∑ ω : Ω, dist.prob ω * ((if Ac ω = false then z else t) + max 0 (diff ω)) =
        (v * z + (1 - v) * t) + ∑ ω : Ω, dist.prob ω * max 0 (diff ω) := by
      have h1 : ∀ ω : Ω, dist.prob ω * ((if Ac ω = false then z else t) + max 0 (diff ω)) =
          (if Ac ω = false then dist.prob ω * z else dist.prob ω * t) + dist.prob ω * max 0 (diff ω) :=
        fun ω => by split_ifs <;> ring
      simp_rw [h1, Finset.sum_add_distrib]
      have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Ω)
        (fun ω => Ac ω = false) (fun ω => dist.prob ω)).symm
      have h1v : ∑ ω : Ω with ¬(Ac ω = false), dist.prob ω = 1 - v := by linarith [hsp, dist.sum_one]
      have hft := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Ω)
        (fun ω => Ac ω = false) (fun ω => if Ac ω = false then dist.prob ω * z else dist.prob ω * t)).symm
      have hf1 : (∑ ω ∈ (Finset.univ : Finset Ω).filter (fun ω => Ac ω = false),
            (if Ac ω = false then dist.prob ω * z else dist.prob ω * t)) = v * z := by
        have hc : (∑ ω ∈ (Finset.univ : Finset Ω).filter (fun ω => Ac ω = false),
              (if Ac ω = false then dist.prob ω * z else dist.prob ω * t)) =
            ∑ ω ∈ (Finset.univ : Finset Ω).filter (fun ω => Ac ω = false), dist.prob ω * z :=
          Finset.sum_congr rfl (fun ω hω => by
            have hmem := (Finset.mem_filter.mp hω).2
            simp [hmem])
        rw [hc, ← Finset.sum_mul]
      have hf2 : (∑ ω ∈ (Finset.univ : Finset Ω).filter (fun ω => ¬(Ac ω = false)),
            (if Ac ω = false then dist.prob ω * z else dist.prob ω * t)) = (1 - v) * t := by
        have hc : (∑ ω ∈ (Finset.univ : Finset Ω).filter (fun ω => ¬(Ac ω = false)),
              (if Ac ω = false then dist.prob ω * z else dist.prob ω * t)) =
            ∑ ω ∈ (Finset.univ : Finset Ω).filter (fun ω => ¬(Ac ω = false)), dist.prob ω * t :=
          Finset.sum_congr rfl (fun ω hω => by
            have hmem := (Finset.mem_filter.mp hω).2
            simp [hmem])
        rw [hc, ← Finset.sum_mul, h1v]
      linarith
    have hmax_cs : ∑ ω : Ω, dist.prob ω * max 0 (diff ω) ≤ Real.sqrt E_2 := by
      have hcs := finDist_cs dist (fun ω => max 0 (diff ω)) (fun _ => 1)
      simp_rw [mul_one, one_pow, mul_one] at hcs
      rw [dist.sum_one, mul_one] at hcs
      have hle_e2 : ∑ ω : Ω, dist.prob ω * (max 0 (diff ω)) ^ 2 ≤ E_2 := by
        refine Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left ?_ (dist.nonneg ω))
        rcases le_total 0 (diff ω) with hp | hn
        · rw [max_eq_right hp]
        · rw [max_eq_left hn, zero_pow (by norm_num)]; exact sq_nonneg _
      have hsum_nn : 0 ≤ ∑ ω : Ω, dist.prob ω * max 0 (diff ω) :=
        Finset.sum_nonneg (fun ω _ => mul_nonneg (dist.nonneg ω) (le_max_left _ _))
      have hsq : (∑ ω : Ω, dist.prob ω * max 0 (diff ω)) ^ 2 ≤ E_2 := le_trans hcs hle_e2
      rw [← Real.sqrt_sq hsum_nn]
      exact Real.sqrt_le_sqrt hsq
    have hv_eq : v * z + (1 - v) * t - x = (v - w) * (z - t) := by rw [hx_eq]; ring
    linarith
  have hg_le : g_plus ≤ (v - w) * (z ^ 2 - β ^ 2) + 2 * z * Real.sqrt E_2 + E_2 := by
    have hpt : ∀ ω : Ω,
        dist.prob ω * (if Ac ω = false then (m ω) ^ 2 else
          β ^ 2 + (1 - β ^ 2) ^ 2 * (m ω) ^ 2 / (1 - β ^ 2 * (m ω) ^ 2)) ≤
          dist.prob ω * ((if Ac ω = false then z ^ 2 else β ^ 2) +
            (2 * z * (if Ac ω = false then diff ω else 0) + (diff ω) ^ 2)) := by
      intro ω
      refine mul_le_mul_of_nonneg_left ?_ (dist.nonneg ω)
      dsimp only [diff]
      split_ifs
      · have hid : (m ω) ^ 2 = z ^ 2 + 2 * z * (m ω - z) + (m ω - z) ^ 2 := by ring
        linarith
      · rw [sub_zero, mul_zero, zero_add]
        have hm2 : (m ω) ^ 2 ≤ 1 := by
          have hp := pow_le_pow_left₀ (hm ω).1 (hm ω).2 2
          rw [one_pow] at hp
          exact hp
        have hb2 : β ^ 2 < 1 := by nlinarith [hβ0, hβ1]
        have hden : 0 < 1 - β ^ 2 * (m ω) ^ 2 := by nlinarith [sq_nonneg β, sq_nonneg (m ω)]
        have hnum : (1 - β ^ 2) ^ 2 ≤ 1 - β ^ 2 * (m ω) ^ 2 := by
          have hid : (1 - β ^ 2 * (m ω) ^ 2) - (1 - β ^ 2) ^ 2 = β ^ 2 * (2 - β ^ 2 - (m ω) ^ 2) := by ring
          have h2 : 0 ≤ 2 - β ^ 2 - (m ω) ^ 2 := by linarith
          nlinarith [sq_nonneg β]
        have hdiv : (1 - β ^ 2) ^ 2 * (m ω) ^ 2 / (1 - β ^ 2 * (m ω) ^ 2) ≤ (m ω) ^ 2 := by
          rw [div_le_iff₀ hden]
          have hmul := mul_le_mul_of_nonneg_right hnum (sq_nonneg (m ω))
          linarith
        linarith
    have hs := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hpt ω)
    have hsplit : ∑ ω : Ω, dist.prob ω * ((if Ac ω = false then z ^ 2 else β ^ 2) +
          (2 * z * (if Ac ω = false then diff ω else 0) + (diff ω) ^ 2)) =
        (v * z ^ 2 + (1 - v) * β ^ 2) +
          2 * z * (∑ ω : Ω, dist.prob ω * (if Ac ω = false then diff ω else 0)) + E_2 := by
      have h1 : ∀ ω : Ω, dist.prob ω * ((if Ac ω = false then z ^ 2 else β ^ 2) +
            (2 * z * (if Ac ω = false then diff ω else 0) + (diff ω) ^ 2)) =
          (if Ac ω = false then dist.prob ω * z ^ 2 else dist.prob ω * β ^ 2) +
            2 * z * (dist.prob ω * (if Ac ω = false then diff ω else 0)) + dist.prob ω * (diff ω) ^ 2 :=
        fun ω => by split_ifs <;> ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Ω)
        (fun ω => Ac ω = false) (fun ω => dist.prob ω)).symm
      have h1v : ∑ ω : Ω with ¬(Ac ω = false), dist.prob ω = 1 - v := by linarith [hsp, dist.sum_one]
      have hft := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Ω)
        (fun ω => Ac ω = false) (fun ω => if Ac ω = false then dist.prob ω * z ^ 2 else dist.prob ω * β ^ 2)).symm
      have hf1 : (∑ ω ∈ (Finset.univ : Finset Ω).filter (fun ω => Ac ω = false),
            (if Ac ω = false then dist.prob ω * z ^ 2 else dist.prob ω * β ^ 2)) = v * z ^ 2 := by
        have hc : (∑ ω ∈ (Finset.univ : Finset Ω).filter (fun ω => Ac ω = false),
              (if Ac ω = false then dist.prob ω * z ^ 2 else dist.prob ω * β ^ 2)) =
            ∑ ω ∈ (Finset.univ : Finset Ω).filter (fun ω => Ac ω = false), dist.prob ω * z ^ 2 :=
          Finset.sum_congr rfl (fun ω hω => by
            have hmem := (Finset.mem_filter.mp hω).2
            simp [hmem])
        rw [hc, ← Finset.sum_mul]
      have hf2 : (∑ ω ∈ (Finset.univ : Finset Ω).filter (fun ω => ¬(Ac ω = false)),
            (if Ac ω = false then dist.prob ω * z ^ 2 else dist.prob ω * β ^ 2)) = (1 - v) * β ^ 2 := by
        have hc : (∑ ω ∈ (Finset.univ : Finset Ω).filter (fun ω => ¬(Ac ω = false)),
              (if Ac ω = false then dist.prob ω * z ^ 2 else dist.prob ω * β ^ 2)) =
            ∑ ω ∈ (Finset.univ : Finset Ω).filter (fun ω => ¬(Ac ω = false)), dist.prob ω * β ^ 2 :=
          Finset.sum_congr rfl (fun ω hω => by
            have hmem := (Finset.mem_filter.mp hω).2
            simp [hmem])
        rw [hc, ← Finset.sum_mul, h1v]
      linarith
    have hdiff_nc_le : ∑ ω : Ω, dist.prob ω * (if Ac ω = false then diff ω else 0) ≤ Real.sqrt E_2 := by
      have hcs := finDist_cs dist (fun ω => if Ac ω = false then diff ω else 0) (fun _ => 1)
      simp_rw [mul_one, one_pow, mul_one] at hcs
      rw [dist.sum_one, mul_one] at hcs
      have hle_e2 : ∑ ω : Ω, dist.prob ω * (if Ac ω = false then diff ω else 0) ^ 2 ≤ E_2 := by
        refine Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left ?_ (dist.nonneg ω))
        dsimp only [diff]
        split_ifs
        · exact le_rfl
        · rw [zero_pow (by norm_num)]; exact sq_nonneg _
      have h1 : ∑ ω : Ω, dist.prob ω * (if Ac ω = false then diff ω else 0) ≤
          |∑ ω : Ω, dist.prob ω * (if Ac ω = false then diff ω else 0)| := le_abs_self _
      have h2 : |∑ ω : Ω, dist.prob ω * (if Ac ω = false then diff ω else 0)| ≤ Real.sqrt E_2 := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_trans hcs hle_e2)
      exact le_trans h1 h2
    have hu_mix : v * z ^ 2 + (1 - v) * β ^ 2 - u = (v - w) * (z ^ 2 - β ^ 2) := by
      rw [hu_eq]; ring
    nlinarith
  have hv_rad : v * (max 0 (z - lam)) ^ 2 ≤
      2 * E_2 + 2 * ∑ ω, dist.prob ω * (max 0 ((if Ac ω = false then m ω else 0) - lam)) ^ 2 := by
    have hpt : ∀ ω : Ω,
        (if Ac ω = false then dist.prob ω * (max 0 (z - lam)) ^ 2 else 0) ≤
          dist.prob ω * (2 * (diff ω) ^ 2 + 2 * (max 0 ((if Ac ω = false then m ω else 0) - lam)) ^ 2) := by
      intro ω
      dsimp only [diff]
      split_ifs
      · refine mul_le_mul_of_nonneg_left ?_ (dist.nonneg ω)
        have h1 : max 0 (z - lam) ≤ |z - m ω| + max 0 (m ω - lam) := by
          refine max_le (by positivity) ?_
          have h2 : z - m ω ≤ |z - m ω| := le_abs_self _
          have h3 : m ω - lam ≤ max 0 (m ω - lam) := le_max_right _ _
          linarith
        have hsq : (max 0 (z - lam)) ^ 2 ≤ (|z - m ω| + max 0 (m ω - lam)) ^ 2 :=
          pow_le_pow_left₀ (le_max_left _ _) h1 2
        have h2ab : (|z - m ω| + max 0 (m ω - lam)) ^ 2 ≤
            2 * (m ω - z) ^ 2 + 2 * (max 0 (m ω - lam)) ^ 2 := by
          have h0 : 0 ≤ (|z - m ω| - max 0 (m ω - lam)) ^ 2 := sq_nonneg _
          have hid : |z - m ω| ^ 2 = (m ω - z) ^ 2 := by rw [sq_abs]; ring
          linarith
        linarith
      · exact mul_nonneg (dist.nonneg ω) (by positivity)
    have hs := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hpt ω)
    have hlhs : ∑ ω : Ω, (if Ac ω = false then dist.prob ω * (max 0 (z - lam)) ^ 2 else 0) =
        v * (max 0 (z - lam)) ^ 2 := by
      rw [← Finset.sum_filter]
      dsimp [v]
      rw [Finset.sum_mul]
    have hrhs : ∑ ω : Ω, dist.prob ω * (2 * (diff ω) ^ 2 + 2 * (max 0 ((if Ac ω = false then m ω else 0) - lam)) ^ 2) =
        2 * E_2 + 2 * ∑ ω, dist.prob ω * (max 0 ((if Ac ω = false then m ω else 0) - lam)) ^ 2 := by
      dsimp [E_2, diff]
      have h1 : ∀ ω : Ω, dist.prob ω * (2 * (m ω - if Ac ω = false then z else 0) ^ 2 +
            2 * (max 0 ((if Ac ω = false then m ω else 0) - lam)) ^ 2) =
          2 * (dist.prob ω * (m ω - if Ac ω = false then z else 0) ^ 2) +
            2 * (dist.prob ω * (max 0 ((if Ac ω = false then m ω else 0) - lam)) ^ 2) := fun ω => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  exact ⟨ha_le, hdiff_lo, hdiff_cs, hg_le, hv_rad⟩

/-- **QC3**: Uniform quartic joint law `B_ord` and `B_free` with squared frame penalties `Δ^2`
and quartic deficit `(η + (z - λ)_+^2)^2 / β^2`, valid in both acquisition orders across
`(3/5, 2/5)` and small-`β` tangent contacts. -/
theorem qc3_uniform_quartic_joint_law :
    (∀ (K H d : ℕ) (ϑ f_n_K f_n_L Δ_L Δ_ord z lam a_K η β δ s g_plus : ℝ),
      0 ≤ ϑ → 0 ≤ f_n_K → 0 ≤ f_n_L → f_n_K ≤ f_n_L → 0 ≤ Δ_L → 0 ≤ Δ_ord →
      0 < β → β ≤ 3 / 5 → 0 < δ → δ ≤ β ^ 2 → β ^ 2 / 2 ≤ δ →
      0 ≤ η → η ≤ β ^ 2 / 10 → 0 ≤ lam → 0 ≤ z → z ≤ 4 * β / 3 → 0 ≤ a_K → 0 ≤ g_plus → 0 ≤ s →
      (1 / 2 : ℝ) * ϑ ≤ s →
      (0.00001 * β ^ 2 ≤ s → (1 / 4 : ℝ) * f_n_K ≤ s) →
      (s < 0.00001 * β ^ 2 → d ≤ K ∧ d ≤ H ∧ (1 / 4 : ℝ) * f_n_L ≤ s) →
      (1 / 2 : ℝ) * max 0 (a_K ^ 2 - z ^ 2) ≤ s →
      g_plus ≤ 20 * β * Real.sqrt s + 40 * s →
      η + max 0 (z - lam) ^ 2 ≤ 40 * β * Real.sqrt s + 80 * s →
      (s < 0.00001 * β ^ 2 → β ^ 2 * Δ_ord ≤ 100 * (g_plus + s)) →
      ∃ c_lo > 0,
        let B_val : ℝ := if d ≤ K ∧ d ≤ H then f_n_L + δ * Δ_ord ^ 2 else 1 + δ
        c_lo * (ϑ + f_n_K + max 0 (a_K ^ 2 - z ^ 2) +
          (η + max 0 (z - lam) ^ 2) ^ 2 / β ^ 2 + min δ B_val) ≤ s) ∧
    (∀ (K H d : ℕ) (ϑ f_n_K f_n_L Δ_ord z lam a_K η β δ : ℝ),
      0 ≤ ϑ → 0 ≤ f_n_K → 0 ≤ f_n_L → 0 ≤ Δ_ord → 0 < β → β ≤ 3 / 5 →
      0 ≤ δ → 0 ≤ η → η ≤ β ^ 2 / 10 → 0 ≤ lam → 0 ≤ z → z ≤ 4 * β / 3 → 0 ≤ a_K →
      let B_val : ℝ := if d ≤ K ∧ d ≤ H then f_n_L + δ * Δ_ord ^ 2 else 1 + δ
      let q_def : ℝ := η + max 0 (z - lam) ^ 2
      let ξ : ℝ := q_def / (15 * β)
      let S_joint : ℝ := ϑ + f_n_K + max 0 (a_K ^ 2 - z ^ 2) + q_def ^ 2 / β ^ 2 + min δ B_val
      ∃ s_ach : ℝ,
        0 ≤ s_ach ∧
        s_ach = ϑ + f_n_K + max 0 (a_K ^ 2 - z ^ 2) +
          (phiCap (z + ξ) - phiCap z - phiCapDeriv z * ξ) + min δ B_val ∧
        (1 / 450 : ℝ) * S_joint ≤ s_ach ∧
        s_ach ≤ S_joint) := by
  refine ⟨?_, ?_⟩
  · intro K H d ϑ f_n_K f_n_L _Δ_L Δ_ord z lam a_K η β δ s g_plus
      hϑ _hfnK0 _hfnK1 hfn_mono _hΔL hΔ_ord hβ0 _hβ_hi _hδ0 hδ_ub _hδ_lo hη0 hη_ub hlam0 hz0 hz_hi
      _haK hg_nn hs_nn hs_th hs_fnK hs_fnL hs_ak hg_sq hs_dem hs_ord
    have hθ_le : ϑ ≤ 2 * s := by linarith
    have hak_le : max 0 (a_K ^ 2 - z ^ 2) ≤ 2 * s := by linarith
    set B_val : ℝ := if d ≤ K ∧ d ≤ H then f_n_L + δ * Δ_ord ^ 2 else 1 + δ
    have hdem_and_B :
        (η + max 0 (z - lam) ^ 2) ^ 2 / β ^ 2 + f_n_K + min δ B_val ≤ 5000000 * s := by
      by_cases hs_big : 0.00001 * β ^ 2 ≤ s
      · have hb_le : β ^ 2 ≤ 100000 * s := by linarith
        have hfnK_le : f_n_K ≤ 4 * s := by linarith [hs_fnK hs_big]
        have hmin_le : min δ B_val ≤ δ := min_le_left _ _
        have hδ_le : δ ≤ 100000 * s := by linarith
        have hrad_le : max 0 (z - lam) ≤ 4 * β / 3 := max_le (by linarith) (by linarith)
        have hrad_sq : max 0 (z - lam) ^ 2 ≤ (16 / 9 : ℝ) * β ^ 2 := by
          have h1 := pow_le_pow_left₀ (le_max_left _ _) hrad_le 2
          linarith
        have hnum_le : η + max 0 (z - lam) ^ 2 ≤ 2 * β ^ 2 := by linarith
        have hnum_nn : 0 ≤ η + max 0 (z - lam) ^ 2 := add_nonneg hη0 (sq_nonneg _)
        have hnum_sq : (η + max 0 (z - lam) ^ 2) ^ 2 ≤ 4 * β ^ 4 := by
          have h1 := pow_le_pow_left₀ hnum_nn hnum_le 2
          linarith
        have hdem_le : (η + max 0 (z - lam) ^ 2) ^ 2 / β ^ 2 ≤ 4 * β ^ 2 := by
          rw [div_le_iff₀ (sq_pos_of_pos hβ0)]
          linarith
        linarith
      · have hs_lt : s < 0.00001 * β ^ 2 := lt_of_not_ge hs_big
        obtain ⟨hdK, hdH, hfnL_le⟩ := hs_fnL hs_lt
        have hB_eq : B_val = f_n_L + δ * Δ_ord ^ 2 := by
          dsimp [B_val]
          split_ifs with hcond
          · rfl
          · exfalso; exact hcond ⟨hdK, hdH⟩
        have hmin_le : min δ B_val ≤ f_n_L + δ * Δ_ord ^ 2 := by
          rw [← hB_eq]; exact min_le_right _ _
        have hfnK_le : f_n_K ≤ 4 * s := by linarith
        have hfnL_le4 : f_n_L ≤ 4 * s := by linarith
        have hsr_lt : Real.sqrt s ≤ 0.004 * β := by
          have h1 : s ≤ (0.004 * β) ^ 2 := by nlinarith [sq_pos_of_pos hβ0]
          have h2 := Real.sqrt_le_sqrt h1
          rwa [Real.sqrt_sq (by linarith)] at h2
        have hs_prod : s ≤ 0.004 * β * Real.sqrt s := by
          have h1 : s = Real.sqrt s * Real.sqrt s := (Real.mul_self_sqrt hs_nn).symm
          have hsr_nn : 0 ≤ Real.sqrt s := Real.sqrt_nonneg _
          nlinarith
        have hdem_lin : η + max 0 (z - lam) ^ 2 ≤ 41 * β * Real.sqrt s := by
          linarith
        have hdem_nn : 0 ≤ η + max 0 (z - lam) ^ 2 := add_nonneg hη0 (sq_nonneg _)
        have hdem_sq_le : (η + max 0 (z - lam) ^ 2) ^ 2 / β ^ 2 ≤ 1681 * s := by
          have hsq : (η + max 0 (z - lam) ^ 2) ^ 2 ≤ (41 * β * Real.sqrt s) ^ 2 :=
            pow_le_pow_left₀ hdem_nn hdem_lin 2
          rw [mul_pow, mul_pow, Real.sq_sqrt hs_nn] at hsq
          rw [div_le_iff₀ (sq_pos_of_pos hβ0)]
          nlinarith
        have hord1 : β ^ 2 * Δ_ord ≤ 2100 * β * Real.sqrt s := by
          have h1 := hs_ord hs_lt
          linarith
        have hord_sq : (β ^ 2 * Δ_ord) ^ 2 ≤ (2100 * β * Real.sqrt s) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (sq_nonneg β) hΔ_ord) hord1 2
        rw [mul_pow, mul_pow, Real.sq_sqrt hs_nn] at hord_sq
        have hδΔ_le : δ * Δ_ord ^ 2 ≤ 4410000 * s := by
          have h1 : δ * Δ_ord ^ 2 ≤ β ^ 2 * Δ_ord ^ 2 :=
            mul_le_mul_of_nonneg_right hδ_ub (sq_nonneg _)
          have h2 : β ^ 2 * (β ^ 2 * Δ_ord ^ 2) = (β ^ 2 * Δ_ord) ^ 2 := by ring
          have h3 : β ^ 2 * (4410000 * s) = 4410000 * β ^ 2 * s := by ring
          have h4 : β ^ 2 * Δ_ord ^ 2 ≤ 4410000 * s := by
            apply le_of_mul_le_mul_left _ (sq_pos_of_pos hβ0)
            nlinarith
          linarith
        linarith
    refine ⟨1 / 5100000, by norm_num, ?_⟩
    dsimp only
    linarith
  · intro K H d ϑ f_n_K f_n_L Δ_ord z lam a_K η β δ hϑ hfnK hfnL hΔ hβ0 hβ_ub hδ hη hη_ub hlam hz0 hz_ub _haK
      B_val q_def ξ S_joint
    have hz_45 : z ≤ 4 / 5 := by linarith only [hz_ub, hβ_ub]
    have hpos_part_le : max 0 (z - lam) ≤ z := max_le hz0 (by linarith only [hlam])
    have hpos_sq_le : max 0 (z - lam) ^ 2 ≤ (4 * β / 3) ^ 2 :=
      pow_le_pow_left₀ (le_max_left _ _) (le_trans hpos_part_le hz_ub) 2
    have hq_nn : 0 ≤ q_def := add_nonneg hη (sq_nonneg _)
    have hq_ub : q_def ≤ 2 * β ^ 2 := by
      dsimp [q_def]
      have hsq_eq : (4 * β / 3) ^ 2 = 16 / 9 * β ^ 2 := by ring
      linarith only [hη_ub, hpos_sq_le, hsq_eq, sq_nonneg β]
    have hξ_nn : 0 ≤ ξ := div_nonneg hq_nn (by positivity)
    have hξ_ub : ξ ≤ 2 / 25 := by
      dsimp [ξ]
      have h1 : q_def / (15 * β) ≤ 2 * β ^ 2 / (15 * β) :=
        div_le_div_of_nonneg_right hq_ub (by positivity)
      have h2 : 2 * β ^ 2 / (15 * β) = 2 * β / 15 := by
        have hsq : 2 * β ^ 2 = (2 * β) * β := by ring
        rw [hsq, mul_div_mul_right (2 * β) 15 hβ0.ne']
      linarith only [h1, h2, hβ_ub]
    have hm_lt1 : z + ξ < 1 := by linarith only [hz_45, hξ_ub]
    have hzm : z ≤ z + ξ := by linarith only [hξ_nn]
    have hbr := phiCap_second_order_bracket hz0 hzm hm_lt1
    have hrem_eq : phiCap (z + ξ) - phiCap z - phiCapDeriv z * ξ =
        phiCap (z + ξ) - phiCap z - phiCapDeriv z * ((z + ξ) - z) := by
      have hid : (z + ξ) - z = ξ := by ring
      rw [hid]
    have h1mz_pos : 0 < 1 - z ^ 2 := by nlinarith only [hz0, hz_45]
    have hphi2_z_ge1 : 1 ≤ phiCapSecondDeriv z := by
      unfold phiCapSecondDeriv
      rw [le_div_iff₀ h1mz_pos]
      nlinarith only [hz0]
    have hm_nn : 0 ≤ z + ξ := add_nonneg hz0 hξ_nn
    have hm_le22 : z + ξ ≤ 22 / 25 := by linarith only [hz_45, hξ_ub]
    have h1mm_lo : 1 / 5 ≤ 1 - (z + ξ) ^ 2 := by nlinarith only [hm_nn, hm_le22]
    have h1mm_pos : 0 < 1 - (z + ξ) ^ 2 := by linarith only [h1mm_lo]
    have hphi2_m_le5 : phiCapSecondDeriv (z + ξ) ≤ 5 := by
      unfold phiCapSecondDeriv
      rw [div_le_iff₀ h1mm_pos]
      linarith only [h1mm_lo]
    have hξ_sq_eq : ξ ^ 2 = (1 / 225 : ℝ) * (q_def ^ 2 / β ^ 2) := by
      dsimp [ξ]; ring
    have hrem_lo : (1 / 450 : ℝ) * (q_def ^ 2 / β ^ 2) ≤
        phiCap (z + ξ) - phiCap z - phiCapDeriv z * ξ := by
      have h1 : (1 / 2 : ℝ) * ((z + ξ) - z) ^ 2 ≤
          phiCapSecondDeriv z / 2 * ((z + ξ) - z) ^ 2 := by
        have hsq : 0 ≤ ((z + ξ) - z) ^ 2 := sq_nonneg _
        linarith only [mul_le_mul_of_nonneg_right (by linarith only [hphi2_z_ge1] :
          (1 / 2 : ℝ) ≤ phiCapSecondDeriv z / 2) hsq]
      have h2 : (1 / 2 : ℝ) * ((z + ξ) - z) ^ 2 = (1 / 450 : ℝ) * (q_def ^ 2 / β ^ 2) := by
        have hid : (z + ξ) - z = ξ := by ring
        rw [hid, hξ_sq_eq]; ring
      linarith only [hbr.1, hrem_eq, h1, h2]
    have hrem_hi : phiCap (z + ξ) - phiCap z - phiCapDeriv z * ξ ≤ q_def ^ 2 / β ^ 2 := by
      have h1 : phiCapSecondDeriv (z + ξ) / 2 * ((z + ξ) - z) ^ 2 ≤
          (5 / 2 : ℝ) * ((z + ξ) - z) ^ 2 := by
        have hsq : 0 ≤ ((z + ξ) - z) ^ 2 := sq_nonneg _
        linarith only [mul_le_mul_of_nonneg_right (by linarith only [hphi2_m_le5] :
          phiCapSecondDeriv (z + ξ) / 2 ≤ 5 / 2) hsq]
      have h2 : (5 / 2 : ℝ) * ((z + ξ) - z) ^ 2 = (1 / 90 : ℝ) * (q_def ^ 2 / β ^ 2) := by
        have hid : (z + ξ) - z = ξ := by ring
        rw [hid, hξ_sq_eq]; ring
      have hqβ_nn : 0 ≤ q_def ^ 2 / β ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith only [hbr.2, hrem_eq, h1, h2, hqβ_nn]
    have hB_nn : 0 ≤ B_val := by
      dsimp [B_val]
      split_ifs
      · exact add_nonneg hfnL (mul_nonneg hδ (sq_nonneg _))
      · linarith only [hδ]
    have hmin_nn : 0 ≤ min δ B_val := le_min hδ hB_nn
    have hpre_nn : 0 ≤ ϑ + f_n_K + max 0 (a_K ^ 2 - z ^ 2) :=
      add_nonneg (add_nonneg hϑ hfnK) (le_max_left _ _)
    set s_ach : ℝ := ϑ + f_n_K + max 0 (a_K ^ 2 - z ^ 2) +
      (phiCap (z + ξ) - phiCap z - phiCapDeriv z * ξ) + min δ B_val
    have hqβ_nn : 0 ≤ q_def ^ 2 / β ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
    have hs_nn : 0 ≤ s_ach := by
      dsimp [s_ach]; linarith only [hpre_nn, hrem_lo, hqβ_nn, hmin_nn]
    refine ⟨s_ach, hs_nn, rfl, ?_, ?_⟩
    · dsimp [s_ach, S_joint]
      linarith only [hpre_nn, hmin_nn, hrem_lo]
    · dsimp [s_ach, S_joint]
      linarith only [hrem_hi]

/-- Local copy of logarithmic depth penalty `f_n(j) = (1 + log l) / l` with `l = min n (max 1 j)`. -/
noncomputable def qcLogDepthPenalty (n j : ℕ) : ℝ :=
  let l : ℕ := min n (max 1 j)
  (1 + Real.log (l : ℝ)) / (l : ℝ)

lemma qcLogDepthPenalty_antitone {n : ℕ} (hn : 1 ≤ n) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    qcLogDepthPenalty n j₂ ≤ qcLogDepthPenalty n j₁ := by
  unfold qcLogDepthPenalty
  set l₁ : ℕ := min n (max 1 j₁)
  set l₂ : ℕ := min n (max 1 j₂)
  have hl₁ : (1 : ℝ) ≤ (l₁ : ℝ) := by exact_mod_cast le_min hn (le_max_left 1 j₁)
  have hl₂ : (1 : ℝ) ≤ (l₂ : ℝ) := by exact_mod_cast le_min hn (le_max_left 1 j₂)
  have hle_nat : l₁ ≤ l₂ :=
    le_min (min_le_left _ _)
      (le_trans (min_le_right _ _) (max_le (le_max_left _ _) (le_trans hj (le_max_right _ _))))
  have hle : (l₁ : ℝ) ≤ (l₂ : ℝ) := by exact_mod_cast hle_nat
  have hmono : AntitoneOn (fun x : ℝ => (1 + Real.log x) / x) (Set.Ici 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1)
      (f' := fun x => -Real.log x / x ^ 2) ?_ ?_ ?_
    · intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
      exact ((continuousAt_const.add (Real.continuousAt_log hx_pos.ne')).div continuousAt_id
        hx_pos.ne').continuousWithinAt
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
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.log_nonneg hx'.le)) (sq_nonneg x)
  exact hmono hl₁ hl₂ hle

/-- Quartic ordered scheduling functional `B_ord = min_{0 ≤ j ≤ L} {f_n(j) + δ * (Δ(L - j))^2}`. -/
noncomputable def qcOrderedQuarticB (L n : ℕ) (δ : ℝ) (Δ : ℕ → ℝ) : ℝ :=
  ((Finset.range (L + 1)).image (fun j => qcLogDepthPenalty n j + δ * (Δ (L - j)) ^ 2)).min'
    (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩)

lemma qcOrderedQuarticB_le {L n : ℕ} {δ : ℝ} {Δ : ℕ → ℝ} {j : ℕ} (hj : j ≤ L) :
    qcOrderedQuarticB L n δ Δ ≤ qcLogDepthPenalty n j + δ * (Δ (L - j)) ^ 2 := by
  unfold qcOrderedQuarticB
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

lemma exists_qcOrderedQuarticB_minimizer (L n : ℕ) (δ : ℝ) (Δ : ℕ → ℝ) :
    ∃ j ≤ L, qcOrderedQuarticB L n δ Δ = qcLogDepthPenalty n j + δ * (Δ (L - j)) ^ 2 := by
  have hne : ((Finset.range (L + 1)).image
      (fun j => qcLogDepthPenalty n j + δ * (Δ (L - j)) ^ 2)).Nonempty :=
    Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨j, hj_range, hj_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
  exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_range), by simpa [qcOrderedQuarticB] using hj_eq.symm⟩

lemma log_two_gt_0693 : (0.693 : ℝ) < Real.log 2 := by
  have hb := (log_one_plus_div_sub_bounds (r := 1 / 3) (by norm_num) (by norm_num) 6).1
  have harg : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num
  rw [harg] at hb
  have hnum : (0.693 : ℝ) < 2 * ∑ j ∈ Finset.range 6, (1 / 3 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  linarith

lemma log_three_gt_109 : (1.09 : ℝ) < Real.log 3 := by
  have hb := (log_one_plus_div_sub_bounds (r := 1 / 2) (by norm_num) (by norm_num) 6).1
  have harg : (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) = 3 := by norm_num
  rw [harg] at hb
  have hnum : (1.09 : ℝ) < 2 * ∑ j ∈ Finset.range 6, (1 / 2 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  linarith

/-- **QC4**: Half-energy scheduling separation (`Γ = (ln L)/(2 L)`, `η = 0`, `λ = 1`):
`r*_free - r_pair - R_0 ≍ (ln L) / L` vs `r*_ord - r_pair - R_0 ≍ (ln L)^2 / (L ln ln L)`. -/
theorem qc4_half_energy_scheduling_separation
    (Δ_C2 : ℕ → ℝ) (δ c_Δ C_Δ : ℝ) (hδ0 : 0 < δ) (hcΔ : 0 < c_Δ) (_hCΔ : 0 < C_Δ)
    (hΔ_nn : ∀ k, 0 ≤ Δ_C2 k)
    (hΔ_anti : ∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → Δ_C2 k₂ ≤ Δ_C2 k₁)
    (hΔsq_at_half : ∀ (L P : ℕ), 2048 ≤ L → L ≤ 2 * P →
      δ * (Δ_C2 P) ^ 2 ≤ C_Δ / ((L : ℝ) * Real.log (L : ℝ)))
    (hΔsq_cutoff : ∀ L : ℕ, 2048 ≤ L →
      let j_cut : ℕ := Nat.floor (3 * (L : ℝ) * Real.log (Real.log (L : ℝ)) / Real.log (L : ℝ))
      c_Δ * ((Real.log (L : ℝ)) ^ 3 / (L : ℝ)) ≤ δ * (Δ_C2 (L - j_cut)) ^ 2) :
    (∀ L : ℕ, 2048 ≤ L →
      let j₀ : ℕ := Nat.floor ((L : ℝ) * Real.log (Real.log (L : ℝ)) / Real.log (L : ℝ))
      let j_cut : ℕ := Nat.floor (3 * (L : ℝ) * Real.log (Real.log (L : ℝ)) / Real.log (L : ℝ))
      let b_free : ℝ := qcLogDepthPenalty L L + δ * (Δ_C2 L) ^ 2
      let b_ord : ℝ := qcOrderedQuarticB L L δ Δ_C2
      let order_free : ℝ := Real.log (L : ℝ) / (L : ℝ)
      let order_pool : ℝ := (Real.log (L : ℝ)) ^ 2 / ((L : ℝ) * Real.log (Real.log (L : ℝ)))
      1 ≤ j₀ ∧ j₀ ≤ L ∧ j_cut ≤ L ∧
      order_free ≤ b_free ∧ b_free ≤ (2 + C_Δ) * order_free ∧
      min (1 / 6 : ℝ) c_Δ * order_pool ≤ b_ord ∧ b_ord ≤ (2 + C_Δ) * order_pool) ∧
    Filter.Tendsto
      (fun L : ℕ =>
        ((Real.log (L : ℝ)) ^ 2 / ((L : ℝ) * Real.log (Real.log (L : ℝ)))) /
          (Real.log (L : ℝ) / (L : ℝ)))
      Filter.atTop Filter.atTop := by
  have hexp2_lt74 : Real.exp 2 < (7.4 : ℝ) := by
    have h1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hlog2048_gt : (7.6 : ℝ) < Real.log (2048 : ℝ) := by
    have h2048 : (2048 : ℝ) = 2 ^ 11 := by norm_num
    rw [h2048, Real.log_pow]
    have hl2 := log_two_gt_0693
    push_cast; linarith
  refine ⟨?_, ?_⟩
  · intro L hL j₀ j_cut b_free b_ord order_free order_pool
    have hL_real : (2048 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
    have hL_ge1 : 1 ≤ L := by omega
    have hlogL_gt_76 : (7.6 : ℝ) < Real.log (L : ℝ) := by
      have h1 : Real.log (2048 : ℝ) ≤ Real.log (L : ℝ) := Real.log_le_log (by norm_num) hL_real
      linarith
    set v : ℝ := Real.log (L : ℝ)
    set u : ℝ := Real.log v
    have hv_gt_4 : 4 < v := by linarith
    have hu_gt_2 : 2 < u := by
      rw [show (2 : ℝ) = Real.log (Real.exp 2) by rw [Real.log_exp]]
      exact Real.log_lt_log (Real.exp_pos 2) (by linarith [hexp2_lt74, hlogL_gt_76])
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
    have hx₀_ge_4 : (4 : ℝ) ≤ (L : ℝ) * u / v := by
      have h1 : (4 : ℝ) < (L : ℝ) / v := by rw [lt_div_iff₀ (by linarith)]; exact h4v_lt_L
      have h2 : (L : ℝ) / v < (L : ℝ) * u / v := by
        rw [div_lt_div_iff_of_pos_right (by linarith)]; nlinarith
      linarith
    have h2_sqrt : 2 * Real.sqrt (L : ℝ) ≤ (L : ℝ) * u / v := by
      have h1 : 2 * Real.sqrt (L : ℝ) ≤ 2 * ((L : ℝ) / v) := by linarith
      have heq : 2 * ((L : ℝ) / v) = (L : ℝ) * 2 / v := by ring
      have h3 : (L : ℝ) * 2 / v ≤ (L : ℝ) * u / v :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu_gt_2.le hL_pos.le) (by linarith)
      linarith [h1, heq, h3]
    have hj₀_ge_sqrt : Real.sqrt (L : ℝ) ≤ (j₀ : ℝ) := by
      have hlt : (L : ℝ) * u / v < (j₀ : ℝ) + 1 := Nat.lt_floor_add_one ((L : ℝ) * u / v)
      have h3 : ((L : ℝ) * u / v) / 2 ≤ (j₀ : ℝ) := by linarith
      linarith [h2_sqrt, h3]
    have hj₀_ge1 : 1 ≤ j₀ := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (L : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      exact_mod_cast (by linarith : (1 : ℝ) ≤ (j₀ : ℝ))
    have hj₀_le_L_real : (j₀ : ℝ) ≤ (L : ℝ) / 3 := by
      have hj_le := Nat.floor_le (by positivity : 0 ≤ (L : ℝ) * u / v)
      have h1 : (L : ℝ) * u / v ≤ (L : ℝ) / 3 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        have hm := mul_le_mul_of_nonneg_left hu3_lt_v.le hL_pos.le
        linarith
      linarith
    have hj₀_le_L : j₀ ≤ L := by exact_mod_cast (by linarith : (j₀ : ℝ) ≤ (L : ℝ))
    have hjcut_le_real : (j_cut : ℝ) ≤ 3 * (L : ℝ) * u / v := Nat.floor_le (by positivity)
    have hu_pos : 0 < u := by linarith only [hu_gt_2]
    have hv_pos : 0 < v := by linarith only [hv_gt_4]
    have hord_nn : 0 ≤ order_pool := by
      dsimp [order_pool, u, v]
      exact div_nonneg (sq_nonneg v) (mul_nonneg hL_pos.le hu_pos.le)
    have hjcut_le_L : j_cut ≤ L := by
      have h1 : 3 * (L : ℝ) * u / v ≤ (L : ℝ) := by
        rw [div_le_iff₀ hv_pos]
        have h0 := mul_le_mul_of_nonneg_left hu3_lt_v.le hL_pos.le
        linarith only [h0]
      exact_mod_cast (by linarith only [hjcut_le_real, h1] : (j_cut : ℝ) ≤ (L : ℝ))
    have hjcut_ge_sqrt : Real.sqrt (L : ℝ) ≤ (j_cut : ℝ) := by
      have hlt : 3 * (L : ℝ) * u / v < (j_cut : ℝ) + 1 := Nat.lt_floor_add_one (3 * (L : ℝ) * u / v)
      have h1sqrt : 1 ≤ Real.sqrt (L : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hL_real])
      have hnn : 0 ≤ (L : ℝ) * u / v := div_nonneg (mul_nonneg hL_pos.le hu_pos.le) hv_pos.le
      have hid : 3 * (L : ℝ) * u / v = 3 * ((L : ℝ) * u / v) := by ring
      linarith only [h2_sqrt, hnn, hid, hlt, h1sqrt]
    have hlog_sqrtL : Real.log (Real.sqrt (L : ℝ)) = v / 2 := by
      have hsq : Real.log (Real.sqrt (L : ℝ) ^ 2) = v := by rw [Real.sq_sqrt hL_pos.le]
      rw [Real.log_pow] at hsq
      push_cast at hsq
      linarith only [hsq]
    have hb_free_lo : order_free ≤ b_free := by
      have hpen : qcLogDepthPenalty L L = (1 + v) / (L : ℝ) := by
        have hm : min L (max 1 L) = L := by omega
        unfold qcLogDepthPenalty; rw [hm]
      have h1 : order_free ≤ qcLogDepthPenalty L L := by
        dsimp [order_free]; rw [hpen]
        exact div_le_div_of_nonneg_right (by dsimp [v]; linarith only) hL_pos.le
      have h2 : 0 ≤ δ * (Δ_C2 L) ^ 2 := mul_nonneg hδ0.le (sq_nonneg _)
      dsimp [b_free]; linarith only [h1, h2]
    have hb_free_hi : b_free ≤ (2 + C_Δ) * order_free := by
      have hpen : qcLogDepthPenalty L L = (1 + v) / (L : ℝ) := by
        have hm : min L (max 1 L) = L := by omega
        unfold qcLogDepthPenalty; rw [hm]
      have hpen_ub : qcLogDepthPenalty L L ≤ 2 * order_free := by
        dsimp [order_free]; rw [hpen, mul_div_assoc']
        exact div_le_div_of_nonneg_right (by linarith only [hv_gt_4]) hL_pos.le
      have hΔ_ub := hΔsq_at_half L L hL (by omega)
      have hΔ_ord : δ * (Δ_C2 L) ^ 2 ≤ C_Δ * order_free := by
        have h1 : 1 / ((L : ℝ) * v) ≤ v / (L : ℝ) := by
          rw [div_le_div_iff₀ (mul_pos hL_pos hv_pos) hL_pos]
          have hv2 : 1 ≤ v ^ 2 := by nlinarith only [hv_gt_4]
          have hm := mul_le_mul_of_nonneg_left hv2 hL_pos.le
          linarith only [hm]
        have hmul := mul_le_mul_of_nonneg_left h1 _hCΔ.le
        have hid1 : C_Δ * (1 / ((L : ℝ) * v)) = C_Δ / ((L : ℝ) * v) := by ring
        have hid2 : C_Δ * (v / (L : ℝ)) = C_Δ * order_free := rfl
        linarith only [hΔ_ub, hmul, hid1, hid2]
      dsimp [b_free]; linarith only [hpen_ub, hΔ_ord]
    have hb_ord_hi : b_ord ≤ (2 + C_Δ) * order_pool := by
      have hB := qcOrderedQuarticB_le (L := L) (n := L) (δ := δ) (Δ := Δ_C2) hj₀_le_L
      have hmin_eq : min L (max 1 j₀) = j₀ := by omega
      have hpen_j0 : qcLogDepthPenalty L j₀ = (1 + Real.log (j₀ : ℝ)) / (j₀ : ℝ) := by
        unfold qcLogDepthPenalty; rw [hmin_eq]
      have hpen_ub : qcLogDepthPenalty L j₀ ≤ (3 / 2 : ℝ) * order_pool := by
        rw [hpen_j0]
        have hj₀_log : 1 + Real.log (j₀ : ℝ) ≤ v := by
          have h1 : (j₀ : ℝ) ≤ (L : ℝ) / 3 := hj₀_le_L_real
          have h2 : Real.log (j₀ : ℝ) ≤ Real.log ((L : ℝ) / 3) :=
            Real.log_le_log (by linarith only [hj₀_ge_sqrt, Real.sqrt_pos.mpr hL_pos]) h1
          rw [Real.log_div hL_pos.ne' (by norm_num)] at h2
          linarith only [h2, log_three_gt_109]
        have hj₀_ge_78 : (7 / 8 : ℝ) * ((L : ℝ) * u / v) ≤ (j₀ : ℝ) := by
          have hlt := Nat.lt_floor_add_one ((L : ℝ) * u / v)
          have h8 : (8 : ℝ) ≤ (L : ℝ) * u / v := by
            have h1 : (4 : ℝ) * v < (L : ℝ) := h4v_lt_L
            have h2 : (4 : ℝ) < (L : ℝ) / v := by rw [lt_div_iff₀ hv_pos]; exact h1
            have h3 : (8 : ℝ) ≤ 2 * ((L : ℝ) / v) := by linarith only [h2]
            have h4 : 2 * ((L : ℝ) / v) ≤ (L : ℝ) * u / v := by
              have hu2 : (2 : ℝ) ≤ u := hu_gt_2.le
              have heq : 2 * ((L : ℝ) / v) = (L : ℝ) * 2 / v := by ring
              rw [heq]
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu2 hL_pos.le) hv_pos.le
            linarith only [h3, h4]
          linarith only [hlt, h8]
        have heq_ord : v / ((7 / 8 : ℝ) * ((L : ℝ) * u / v)) = (8 / 7 : ℝ) * order_pool := by
          dsimp [order_pool, u, v]
          field_simp [hL_pos.ne', hv_pos.ne', hu_pos.ne']
        have h78_pos : 0 < (7 / 8 : ℝ) * ((L : ℝ) * u / v) :=
          mul_pos (by norm_num) (div_pos (mul_pos hL_pos hu_pos) hv_pos)
        have hdiv1 : (1 + Real.log (j₀ : ℝ)) / (j₀ : ℝ) ≤ v / ((7 / 8 : ℝ) * ((L : ℝ) * u / v)) :=
          div_le_div₀ hv_pos.le hj₀_log h78_pos hj₀_ge_78
        linarith only [hdiv1, heq_ord, hord_nn]
      have hrem_ge : L ≤ 2 * (L - j₀) := by
        have h2 : 2 * j₀ ≤ L := by exact_mod_cast (by linarith only [hj₀_le_L_real, hL_pos] : (2 * j₀ : ℝ) ≤ (L : ℝ))
        omega
      have hΔ_ub := hΔsq_at_half L (L - j₀) hL hrem_ge
      have hΔ_ord : δ * (Δ_C2 (L - j₀)) ^ 2 ≤ C_Δ * order_pool := by
        have h1 : 1 / ((L : ℝ) * v) ≤ order_pool := by
          dsimp [order_pool, u, v]
          rw [div_le_div_iff₀ (mul_pos hL_pos hv_pos) (mul_pos hL_pos hu_pos)]
          have huv : u ≤ v := by linarith only [hu3_lt_v, hu_gt_2]
          have hv1 : 1 ≤ v := by linarith only [hv_gt_4]
          have hv2 : v ≤ v ^ 2 := le_self_pow₀ hv1 (by norm_num)
          have hv3 : v ^ 2 ≤ v ^ 3 := by
            rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg v) hv1
          have h2 : u ≤ v ^ 3 := le_trans huv (le_trans hv2 hv3)
          have hm := mul_le_mul_of_nonneg_left h2 hL_pos.le
          linarith only [hm]
        have hmul := mul_le_mul_of_nonneg_left h1 _hCΔ.le
        have hid : C_Δ * (1 / ((L : ℝ) * v)) = C_Δ / ((L : ℝ) * v) := by ring
        linarith only [hΔ_ub, hmul, hid]
      have h32_2 : (3 / 2 : ℝ) * order_pool + C_Δ * order_pool ≤ (2 + C_Δ) * order_pool := by
        nlinarith only [hord_nn]
      dsimp [b_ord]; linarith only [hB, hpen_ub, hΔ_ord, h32_2]
    have hb_ord_lo : min (1 / 6 : ℝ) c_Δ * order_pool ≤ b_ord := by
      obtain ⟨j, hj_le, hj_eq⟩ := exists_qcOrderedQuarticB_minimizer L L δ Δ_C2
      dsimp [b_ord]
      rw [hj_eq]
      by_cases hj_cut : j ≤ j_cut
      · have hpen_le : min (1 / 6 : ℝ) c_Δ * order_pool ≤ qcLogDepthPenalty L j := by
          by_cases hj0 : j = 0
          · subst hj0
            have hpen0 : qcLogDepthPenalty L 0 = 1 := by
              unfold qcLogDepthPenalty
              have hm : min L (max 1 0) = 1 := by omega
              rw [hm]; simp only [Nat.cast_one, Real.log_one, add_zero, div_one]
            have hord_le1 : order_pool ≤ 1 := by
              dsimp [order_pool, u, v]; rw [div_le_one (mul_pos hL_pos hu_pos)]
              have h1 : v ^ 2 ≤ (L : ℝ) := hvsq_lt_L.le
              have h2 : (L : ℝ) * 1 ≤ (L : ℝ) * u :=
                mul_le_mul_of_nonneg_left (by linarith only [hu_gt_2]) hL_pos.le
              linarith only [h1, h2]
            have hmin1 : min (1 / 6 : ℝ) c_Δ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
            have hm := mul_le_mul hmin1 hord_le1 hord_nn zero_le_one
            linarith only [hpen0, hm]
          · have hanti := qcLogDepthPenalty_antitone hL_ge1 hj_cut
            have hmin_eq : min L (max 1 j_cut) = j_cut := by omega
            have hpen_cut : qcLogDepthPenalty L j_cut = (1 + Real.log (j_cut : ℝ)) / (j_cut : ℝ) := by
              unfold qcLogDepthPenalty; rw [hmin_eq]
            have hlog_cut : v / 2 ≤ 1 + Real.log (j_cut : ℝ) := by
              have h1 : Real.log (Real.sqrt (L : ℝ)) ≤ Real.log (j_cut : ℝ) :=
                Real.log_le_log (Real.sqrt_pos.mpr hL_pos) hjcut_ge_sqrt
              linarith only [hlog_sqrtL, h1]
            have hjcut_pos : 0 < (j_cut : ℝ) :=
              lt_of_lt_of_le (Real.sqrt_pos.mpr hL_pos) hjcut_ge_sqrt
            have hdiv_cut : (v / 2) / (3 * (L : ℝ) * u / v) ≤ (1 + Real.log (j_cut : ℝ)) / (j_cut : ℝ) :=
              div_le_div₀ (by linarith only [hv_pos, hlog_cut]) hlog_cut hjcut_pos hjcut_le_real
            have hid : (v / 2) / (3 * (L : ℝ) * u / v) = (1 / 6 : ℝ) * order_pool := by
              dsimp [order_pool, u, v]
              field_simp [hL_pos.ne', hv_pos.ne', hu_pos.ne']
              ring
            have hmin_le : min (1 / 6 : ℝ) c_Δ * order_pool ≤ (1 / 6 : ℝ) * order_pool :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) hord_nn
            linarith only [hanti, hpen_cut, hdiv_cut, hid, hmin_le]
        have hδ_nn : 0 ≤ δ * (Δ_C2 (L - j)) ^ 2 := mul_nonneg hδ0.le (sq_nonneg _)
        linarith only [hpen_le, hδ_nn]
      · have hj_gt : j_cut < j := lt_of_not_ge hj_cut
        have hrem_le : L - j ≤ L - j_cut := Nat.sub_le_sub_left hj_gt.le L
        have hΔ_mono : Δ_C2 (L - j_cut) ≤ Δ_C2 (L - j) := hΔ_anti hrem_le
        have hΔsq_mono : δ * (Δ_C2 (L - j_cut)) ^ 2 ≤ δ * (Δ_C2 (L - j)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hΔ_nn _) hΔ_mono 2) hδ0.le
        have hcut := hΔsq_cutoff L hL
        have hord_ge : order_pool ≤ v ^ 3 / (L : ℝ) := by
          dsimp [order_pool, u, v]
          rw [div_le_div_iff₀ (mul_pos hL_pos hu_pos) hL_pos]
          have h1 : 1 ≤ v * u :=
            one_le_mul_of_one_le_of_one_le (by linarith only [hv_gt_4]) (by linarith only [hu_gt_2])
          have h2 : v ^ 2 * 1 ≤ v ^ 2 * (v * u) := mul_le_mul_of_nonneg_left h1 (sq_nonneg v)
          have h3 : (v ^ 2) * (L : ℝ) ≤ (v ^ 3 * u) * (L : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [h2]) hL_pos.le
          linarith only [h3]
        have hcΔ_le : min (1 / 6 : ℝ) c_Δ * order_pool ≤ c_Δ * order_pool :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hord_nn
        have hmul := mul_le_mul_of_nonneg_left hord_ge hcΔ.le
        have hpen_nn : 0 ≤ qcLogDepthPenalty L j := by
          unfold qcLogDepthPenalty
          set l : ℕ := min L (max 1 j)
          have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast le_min hL_ge1 (le_max_left 1 j)
          have hl_pos : (0 : ℝ) < (l : ℝ) := by linarith only [hl1]
          exact div_nonneg (by linarith only [Real.log_nonneg hl1]) hl_pos.le
        linarith only [hΔsq_mono, hcut, hmul, hcΔ_le, hpen_nn]
    exact ⟨hj₀_ge1, hj₀_le_L, hjcut_le_L, hb_free_lo, hb_free_hi, hb_ord_lo, hb_ord_hi⟩
  · rw [Filter.tendsto_atTop_atTop]
    intro M
    let B : ℝ := max 2 (2 * M)
    refine ⟨max 2048 (Nat.ceil (Real.exp (Real.exp B))), fun L hL => ?_⟩
    have hL_2048 : 2048 ≤ L := le_trans (le_max_left _ _) hL
    have hL_exp : Nat.ceil (Real.exp (Real.exp B)) ≤ L := le_trans (le_max_right _ _) hL
    have hL_real : (2048 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_2048
    have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
    have hL_exp_real : Real.exp (Real.exp B) ≤ (L : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hL_exp)
    have hlogL_gt : (7.6 : ℝ) < Real.log (L : ℝ) := by
      have h1 : Real.log (2048 : ℝ) ≤ Real.log (L : ℝ) := Real.log_le_log (by norm_num) hL_real
      linarith
    have hexpB_le_logL : Real.exp B ≤ Real.log (L : ℝ) := by
      have h1 := Real.log_le_log (Real.exp_pos _) hL_exp_real
      rwa [Real.log_exp] at h1
    have hB_le_llL : B ≤ Real.log (Real.log (L : ℝ)) := by
      have h1 := Real.log_le_log (Real.exp_pos B) hexpB_le_logL
      rwa [Real.log_exp] at h1
    set u : ℝ := Real.log (Real.log (L : ℝ))
    have hu_ge2 : 2 ≤ u := le_trans (le_max_left _ _) hB_le_llL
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
    have hB_M : M ≤ B / 2 := by have h1 : 2 * M ≤ B := le_max_right _ _; linarith
    linarith

/-- Uniform maximal scheduling gap quantities `Q`, `T`, `A = (1 + T) / ln(e + T)`. -/
noncomputable def qc5Q (δ kappa f_nL : ℝ) (k : ℕ) : ℝ := δ * kappa ^ (2 * k) / f_nL
noncomputable def qc5T (N L : ℕ) (Q : ℝ) : ℝ := ((N : ℝ) / (L : ℝ)) * Real.log (Real.exp 1 + Q)
noncomputable def qc5A (T : ℝ) : ℝ := (1 + T) / Real.log (Real.exp 1 + T)

private lemma log_exp1_add_ge_one {T : ℝ} (hT : 0 ≤ T) :
    1 ≤ Real.log (Real.exp 1 + T) := by
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 + T) := Real.log_le_log (Real.exp_pos 1) (by linarith)

/-- **QC5**: Uniform maximal scheduling gap ratio `A = (1 + T) / ln(e + T)`:
`1 ≤ A`, `exp(T / (2 A)) ≤ √(e + T) ≤ 3 A`, uniform upper ratio `O(A)`, and attainment `Ω(A)`
via `e^{k x} (1 + √x)^k = Q` and cutoff `j_* = ⌈4 N ln T / T⌉`. -/
theorem qc5_uniform_maximal_scheduling_gap :
    (∀ T : ℝ, 0 ≤ T →
      1 ≤ qc5A T ∧
      Real.exp (T / (2 * qc5A T)) ≤ Real.sqrt (Real.exp 1 + T) ∧
      Real.sqrt (Real.exp 1 + T) ≤ 3 * qc5A T) ∧
    (∀ (L N k : ℕ) (δ kappa : ℝ) (Δ : ℕ → ℝ),
      1 ≤ L → 1 ≤ N → N ≤ L → 1 ≤ k → 0 < δ → 0 ≤ kappa → (∀ P, 0 ≤ Δ P) →
      let f_nL : ℝ := qcLogDepthPenalty N L
      let Q := qc5Q δ kappa f_nL k
      let T := qc5T N L Q
      let A := qc5A T
      let j : ℕ := Nat.floor ((N : ℝ) / (8 * (k : ℝ) * A))
      (Δ (L - j)) ^ 2 ≤ 4 * Real.exp (T / (2 * A)) * (Δ L) ^ 2 →
      ∃ C_gap : ℝ, 0 < C_gap ∧
        qcLogDepthPenalty N j ≤ 16 * (k : ℝ) * A * f_nL ∧
        Real.exp (T / (2 * A)) ≤ 3 * A ∧
        qcOrderedQuarticB L N δ Δ ≤ C_gap * A * (f_nL + δ * (Δ L) ^ 2)) ∧
    (∀ (N L : ℕ) (T δ : ℝ) (Δ : ℕ → ℝ),
      1 ≤ N → N ≤ L → 14 ≤ T → T ^ 2 ≤ (N : ℝ) → 0 < δ →
      (∀ P, 0 ≤ Δ P) →
      (∀ ⦃P₁ P₂ : ℕ⦄, P₁ ≤ P₂ → Δ P₂ ≤ Δ P₁) →
      let j_star : ℕ := Nat.ceil (4 * (N : ℝ) * Real.log T / T)
      let A := qc5A T
      (1 / 10 : ℝ) * A * qcLogDepthPenalty N L ≤ δ * (Δ (L - j_star)) ^ 2 →
      (1 / 17 : ℝ) * A * qcLogDepthPenalty N L ≤ qcOrderedQuarticB L N δ Δ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T hT
    have he_ge1 : 1 ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ); linarith
    have he_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have heT_ge1 : 1 ≤ Real.exp 1 + T := by linarith
    have heT_pos : 0 < Real.exp 1 + T := by linarith
    have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 + T) := log_exp1_add_ge_one hT
    have hlog_le_1T : Real.log (Real.exp 1 + T) ≤ 1 + T := by
      have hdiv : Real.log (Real.exp 1 + T) = 1 + Real.log ((Real.exp 1 + T) / Real.exp 1) := by
        rw [Real.log_div heT_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]; ring
      have hlog_sub := Real.log_le_sub_one_of_pos (div_pos heT_pos (Real.exp_pos 1))
      have hfrac : (Real.exp 1 + T) / Real.exp 1 - 1 = T / Real.exp 1 := by
        field_simp [(Real.exp_pos 1).ne']; ring
      have hT_le : T / Real.exp 1 ≤ T := div_le_self hT he_ge1
      linarith
    have hA_ge1 : 1 ≤ qc5A T := by
      unfold qc5A
      rwa [one_le_div (by linarith)]
    have hT_div : T / (2 * qc5A T) ≤ Real.log (Real.exp 1 + T) / 2 := by
      unfold qc5A
      have hid : T / (2 * ((1 + T) / Real.log (Real.exp 1 + T))) =
          (T / (1 + T)) * (Real.log (Real.exp 1 + T) / 2) := by
        field_simp [(by linarith : (1 + T) ≠ 0), (by linarith : Real.log (Real.exp 1 + T) ≠ 0)]
      rw [hid]
      have hratio : T / (1 + T) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      exact mul_le_of_le_one_left (by linarith) hratio
    have hexp_le : Real.exp (T / (2 * qc5A T)) ≤ Real.sqrt (Real.exp 1 + T) := by
      have h1 := Real.exp_le_exp.mpr hT_div
      have heq : Real.exp (Real.log (Real.exp 1 + T) / 2) = Real.sqrt (Real.exp 1 + T) := by
        rw [← Real.sqrt_sq (Real.exp_pos _).le, sq, ← Real.exp_add, add_halves, Real.exp_log heT_pos]
      linarith
    have hlog_le_sqrt : Real.log (Real.exp 1 + T) ≤ Real.sqrt (Real.exp 1 + T) := by
      set a := Real.exp 1 + T
      set y := Real.sqrt a
      have hy_ge1 : 1 ≤ y := by
        dsimp [y]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt heT_ge1
      set w := Real.sqrt y
      have hw_ge1 : 1 ≤ w := by
        dsimp [w]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hy_ge1
      have hw_pos : 0 < w := by linarith
      have ha_eq : w ^ 4 = a := by
        have h1 : w ^ 2 = y := Real.sq_sqrt (by linarith)
        have h2 : y ^ 2 = a := Real.sq_sqrt heT_pos.le
        calc w ^ 4 = (w ^ 2) ^ 2 := by ring
          _ = y ^ 2 := by rw [h1]
          _ = a := h2
      have hlog_a : Real.log a = 4 * Real.log w := by
        rw [← ha_eq, Real.log_pow]
        push_cast; rfl
      have hlog_w : Real.log w ≤ w - 1 := Real.log_le_sub_one_of_pos hw_pos
      have hquad : 4 * (w - 1) ≤ w ^ 2 := by
        have h1 : 0 ≤ (w - 2) ^ 2 := sq_nonneg _; linarith
      have hw2_eq : w ^ 2 = y := Real.sq_sqrt (by linarith)
      linarith
    have hsqrt_le_3A : Real.sqrt (Real.exp 1 + T) ≤ 3 * qc5A T := by
      unfold qc5A
      rw [mul_div_assoc', le_div_iff₀ (by linarith)]
      have h1 : Real.sqrt (Real.exp 1 + T) * Real.log (Real.exp 1 + T) ≤
          Real.sqrt (Real.exp 1 + T) * Real.sqrt (Real.exp 1 + T) :=
        mul_le_mul_of_nonneg_left hlog_le_sqrt (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt heT_pos.le] at h1
      have h2 : Real.exp 1 + T ≤ 3 * (1 + T) := by linarith
      linarith
    exact ⟨hA_ge1, hexp_le, hsqrt_le_3A⟩
  · intro L N k δ kappa Δ hL hN hNL hk hδ hκ hΔ_nn f_nL Q T A j hΔ_rat
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hmin_NL : min N (max 1 L) = N := min_eq_left (le_trans hNL (le_max_right 1 L))
    have hf_eq : f_nL = (1 + Real.log (N : ℝ)) / (N : ℝ) := by
      dsimp [f_nL, qcLogDepthPenalty]
      rw [hmin_NL]
    have hf_pos : 0 < f_nL := by
      rw [hf_eq]
      exact div_pos (by linarith only [Real.log_nonneg hN_ge1]) hN_pos
    have h1_div_N_le : 1 / (N : ℝ) ≤ f_nL := by
      rw [hf_eq]
      exact div_le_div_of_nonneg_right (by linarith only [Real.log_nonneg hN_ge1]) hN_pos.le
    have hQ_nn : 0 ≤ Q := by
      dsimp [Q, qc5Q]
      exact div_nonneg (mul_nonneg hδ.le (pow_nonneg hκ _)) hf_pos.le
    have hT_nn : 0 ≤ T := by
      dsimp [T, qc5T]
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
      have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 + Q) := log_exp1_add_ge_one hQ_nn
      exact mul_nonneg (div_nonneg hN_pos.le hL_pos.le) (by linarith only [hlog_ge1])
    have he_ge1 : 1 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    have he_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have heT_pos : 0 < Real.exp 1 + T := by linarith only [Real.exp_pos 1, hT_nn]
    have heT_ge1 : 1 ≤ Real.exp 1 + T := by linarith only [he_ge1, hT_nn]
    have hlogT_ge1 : 1 ≤ Real.log (Real.exp 1 + T) := log_exp1_add_ge_one hT_nn
    have hA_ge1 : 1 ≤ A := by
      dsimp [A, qc5A]
      have hlog_le : Real.log (Real.exp 1 + T) ≤ 1 + T := by
        have hdiv : Real.log (Real.exp 1 + T) = 1 + Real.log ((Real.exp 1 + T) / Real.exp 1) := by
          rw [Real.log_div heT_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]; ring
        have hsub := Real.log_le_sub_one_of_pos (div_pos heT_pos (Real.exp_pos 1))
        have hfrac : (Real.exp 1 + T) / Real.exp 1 - 1 = T / Real.exp 1 := by
          field_simp [(Real.exp_pos 1).ne']; ring
        have hT_le : T / Real.exp 1 ≤ T := div_le_self hT_nn he_ge1
        linarith only [hdiv, hsub, hfrac, hT_le]
      rwa [one_le_div (by linarith only [hlogT_ge1])]
    have hA_prop : Real.exp (T / (2 * A)) ≤ 3 * A := by
      have hT_div : T / (2 * A) ≤ Real.log (Real.exp 1 + T) / 2 := by
        dsimp [A, qc5A]
        have hid : T / (2 * ((1 + T) / Real.log (Real.exp 1 + T))) =
            (T / (1 + T)) * (Real.log (Real.exp 1 + T) / 2) := by
          field_simp [(by linarith only [hT_nn] : (1 + T) ≠ 0),
            (by linarith only [hlogT_ge1] : Real.log (Real.exp 1 + T) ≠ 0)]
        rw [hid]
        exact mul_le_of_le_one_left (by linarith only [hlogT_ge1])
          (by rw [div_le_one (by linarith only [hT_nn])]; linarith only [hT_nn])
      have hexp_le : Real.exp (T / (2 * A)) ≤ Real.sqrt (Real.exp 1 + T) := by
        have h1 := Real.exp_le_exp.mpr hT_div
        have heq : Real.exp (Real.log (Real.exp 1 + T) / 2) = Real.sqrt (Real.exp 1 + T) := by
          rw [← Real.sqrt_sq (Real.exp_pos _).le, sq, ← Real.exp_add, add_halves, Real.exp_log heT_pos]
        linarith only [h1, heq]
      set a := Real.exp 1 + T
      have ha_nn : 0 ≤ a := by dsimp [a]; linarith only [Real.exp_pos 1, hT_nn]
      set w := Real.sqrt (Real.sqrt a)
      have hy1 : 1 ≤ Real.sqrt a := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt heT_ge1
      have hw1 : 1 ≤ w := by dsimp [w]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hy1
      have ha_eq : w ^ 4 = a := by
        have h1 : w ^ 2 = Real.sqrt a := Real.sq_sqrt (Real.sqrt_nonneg _)
        have h2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha_nn
        calc w ^ 4 = (w ^ 2) ^ 2 := by ring
          _ = Real.sqrt a ^ 2 := by rw [h1]
          _ = a := h2
      have hlog_a : Real.log a = 4 * Real.log w := by rw [← ha_eq, Real.log_pow]; push_cast; rfl
      have hlog_w : Real.log w ≤ w - 1 := Real.log_le_sub_one_of_pos (by linarith only [hw1])
      have hquad : 4 * (w - 1) ≤ w ^ 2 := by have h0 : 0 ≤ (w - 2) ^ 2 := sq_nonneg _; linarith only [h0]
      have hw2_eq : w ^ 2 = Real.sqrt a := Real.sq_sqrt (Real.sqrt_nonneg _)
      have hlog_sqrt : Real.log a ≤ Real.sqrt a := by linarith only [hlog_a, hlog_w, hquad, hw2_eq]
      have hsqrt_3A : Real.sqrt a ≤ 3 * A := by
        dsimp [A, qc5A]
        rw [mul_div_assoc', le_div_iff₀ (by linarith only [hlogT_ge1])]
        have h1 : Real.sqrt a * Real.log a ≤ Real.sqrt a * Real.sqrt a :=
          mul_le_mul_of_nonneg_left hlog_sqrt (Real.sqrt_nonneg _)
        rw [Real.mul_self_sqrt ha_nn] at h1
        linarith only [h1, he_lt3, hT_nn]
      linarith only [hexp_le, hsqrt_3A]
    have h8kA_ge1 : (1 : ℝ) ≤ 8 * (k : ℝ) * A := by nlinarith only [hk_ge1, hA_ge1]
    have hj_le_L : j ≤ L := by
      have hdiv_le : (N : ℝ) / (8 * (k : ℝ) * A) ≤ (N : ℝ) := div_le_self hN_pos.le h8kA_ge1
      exact le_trans (Nat.floor_le_of_le hdiv_le) hNL
    have hj_bound : qcLogDepthPenalty N j ≤ 16 * (k : ℝ) * A * f_nL := by
      rcases Nat.eq_zero_or_pos j with hj0 | hj_pos
      · have hpen0 : qcLogDepthPenalty N j = 1 := by
          unfold qcLogDepthPenalty
          rw [hj0]
          have hmin0 : min N (max 1 0) = 1 := by
            rw [max_eq_left (Nat.zero_le 1), min_eq_right hN]
          rw [hmin0]
          simp
        have hlt_one : (N : ℝ) / (8 * (k : ℝ) * A) < 1 := by
          have hfl := Nat.lt_floor_add_one ((N : ℝ) / (8 * (k : ℝ) * A))
          change (N : ℝ) / (8 * (k : ℝ) * A) < (j : ℝ) + 1 at hfl
          rw [hj0] at hfl
          linarith only [hfl]
        have hN_lt : (N : ℝ) < 8 * (k : ℝ) * A := (div_lt_one (by linarith only [h8kA_ge1])).mp hlt_one
        have h2_le : 1 ≤ 16 * (k : ℝ) * A / (N : ℝ) := by
          rw [one_le_div hN_pos]
          linarith only [hN_lt, hN_pos, h8kA_ge1]
        have hmul := mul_le_mul_of_nonneg_left h1_div_N_le (by linarith only [h8kA_ge1] : 0 ≤ 16 * (k : ℝ) * A)
        have hid : 16 * (k : ℝ) * A * (1 / (N : ℝ)) = 16 * (k : ℝ) * A / (N : ℝ) := by ring
        linarith only [hpen0, h2_le, hmul, hid]
      · have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_pos
        have hlt_2j : (N : ℝ) / (8 * (k : ℝ) * A) < 2 * (j : ℝ) := by
          have hfl := Nat.lt_floor_add_one ((N : ℝ) / (8 * (k : ℝ) * A))
          change (N : ℝ) / (8 * (k : ℝ) * A) < (j : ℝ) + 1 at hfl
          linarith only [hfl, hj_ge1]
        have hN_le_16 : (N : ℝ) ≤ 16 * (k : ℝ) * A * (j : ℝ) := by
          have hmul := (div_lt_iff₀ (by linarith only [h8kA_ge1] : 0 < 8 * (k : ℝ) * A)).mp hlt_2j
          linarith only [hmul]
        rcases le_or_gt N j with hNj | hjN
        · have hmin_eq : min N (max 1 j) = N :=
            min_eq_left (le_trans hNj (le_max_right 1 j))
          have hpen_eq : qcLogDepthPenalty N j = f_nL := by
            unfold qcLogDepthPenalty
            rw [hmin_eq, hf_eq]
          have hkA_ge1 : 1 ≤ 16 * (k : ℝ) * A := by nlinarith only [hk_ge1, hA_ge1]
          rw [hpen_eq]
          exact le_mul_of_one_le_left hf_pos.le hkA_ge1
        · have hmin_eq : min N (max 1 j) = j := by
            rw [max_eq_right hj_pos, min_eq_right hjN.le]
          have hpen_eq : qcLogDepthPenalty N j = (1 + Real.log (j : ℝ)) / (j : ℝ) := by
            unfold qcLogDepthPenalty
            rw [hmin_eq]
          have hj_pos_r : (0 : ℝ) < (j : ℝ) := by linarith only [hj_ge1]
          have hj_le_N : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hjN.le
          have hlog_le : Real.log (j : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hj_pos_r hj_le_N
          have h1log_nn : 0 ≤ 1 + Real.log (N : ℝ) := by linarith only [Real.log_nonneg hN_ge1]
          have hstep1 : (1 + Real.log (j : ℝ)) / (j : ℝ) ≤ (1 + Real.log (N : ℝ)) / (j : ℝ) :=
            div_le_div_of_nonneg_right (by linarith only [hlog_le]) hj_pos_r.le
          have hinv_le : 1 / (j : ℝ) ≤ 16 * (k : ℝ) * A / (N : ℝ) := by
            rw [div_le_div_iff₀ hj_pos_r hN_pos]
            linarith only [hN_le_16]
          have hstep2 := mul_le_mul_of_nonneg_left hinv_le h1log_nn
          have hid1 : (1 + Real.log (N : ℝ)) * (1 / (j : ℝ)) = (1 + Real.log (N : ℝ)) / (j : ℝ) := by ring
          have hid2 : (1 + Real.log (N : ℝ)) * (16 * (k : ℝ) * A / (N : ℝ)) =
              16 * (k : ℝ) * A * ((1 + Real.log (N : ℝ)) / (N : ℝ)) := by ring
          rw [hf_eq]
          linarith only [hpen_eq, hstep1, hstep2, hid1, hid2]
    refine ⟨16 * (k : ℝ) + 13, by positivity, hj_bound, hA_prop, ?_⟩
    have hB_le := qcOrderedQuarticB_le (L := L) (n := N) (δ := δ) (Δ := Δ) hj_le_L
    have h4exp_le : 4 * Real.exp (T / (2 * A)) ≤ 12 * A := by linarith only [hA_prop]
    have hΔ_sq_nn : 0 ≤ (Δ L) ^ 2 := sq_nonneg _
    have hframe_le : δ * (Δ (L - j)) ^ 2 ≤ 12 * A * (δ * (Δ L) ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hΔ_rat hδ.le
      have h1 : δ * (4 * Real.exp (T / (2 * A)) * (Δ L) ^ 2) ≤ δ * (12 * A * (Δ L) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4exp_le hΔ_sq_nn) hδ.le
      linarith only [hm, h1]
    have hrhs_cmp : 16 * (k : ℝ) * A * f_nL + 12 * A * (δ * (Δ L) ^ 2) ≤
        (16 * (k : ℝ) + 13) * A * (f_nL + δ * (Δ L) ^ 2) := by
      have hid : (16 * (k : ℝ) + 13) * A * (f_nL + δ * (Δ L) ^ 2) -
          (16 * (k : ℝ) * A * f_nL + 12 * A * (δ * (Δ L) ^ 2)) =
          13 * (A * f_nL) + (16 * (k : ℝ) + 1) * (A * (δ * (Δ L) ^ 2)) := by ring
      have h_rem : 0 ≤ 13 * (A * f_nL) + (16 * (k : ℝ) + 1) * (A * (δ * (Δ L) ^ 2)) := by
        have hA_nn : 0 ≤ A := by linarith only [hA_ge1]
        positivity
      linarith only [hid, h_rem]
    linarith only [hB_le, hj_bound, hframe_le, hrhs_cmp]
  · intro N L T δ Δ hN hNL hT14 hT2_N hδ hΔ_nn hΔ_anti j_star A hΔ_jump
    have hT_pos : 0 < T := by linarith only [hT14]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have he1_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hexp5_lt : Real.exp 5 < 196 := by
      have he5 : Real.exp 5 = (Real.exp 1) ^ 5 := by
        have harg : (5 : ℝ) = 1 + 1 + 1 + 1 + 1 := by norm_num
        rw [harg, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
        ring
      have hpow : (Real.exp 1) ^ 5 < (2.7182818286 : ℝ) ^ 5 :=
        pow_lt_pow_left₀ he1_lt (Real.exp_pos 1).le (by norm_num)
      have hnum : (2.7182818286 : ℝ) ^ 5 < 196 := by norm_num
      linarith only [he5, hpow, hnum]
    have hexp52_lt : Real.exp (5 / 2 : ℝ) < 14 := by
      have hsq : (Real.exp (5 / 2 : ℝ)) ^ 2 = Real.exp 5 := by
        have harg : (5 / 2 : ℝ) + 5 / 2 = 5 := by norm_num
        rw [sq, ← Real.exp_add, harg]
      nlinarith only [Real.exp_pos (5 / 2 : ℝ), hexp5_lt, hsq]
    have h52_lt_logT : 5 / 2 < Real.log T := by
      rw [← Real.log_exp (5 / 2 : ℝ)]
      exact Real.log_lt_log (Real.exp_pos _) (lt_of_lt_of_le hexp52_lt hT14)
    have hlogT_pos : 0 < Real.log T := by linarith only [h52_lt_logT]
    have h4logT_lt_T : 4 * Real.log T < T := by
      set u : ℝ := Real.log T
      set t : ℝ := u - 5 / 2
      have hu_pos : 0 < u := hlogT_pos
      have ht_pos : 0 < t := by dsimp [t]; linarith only [h52_lt_logT]
      have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 5
      have hs_eq : (∑ i ∈ Finset.range 5, u ^ i / (i.factorial : ℝ)) =
          1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial, Nat.cast_one, Nat.cast_ofNat]
        ring
      have hexp_u : Real.exp u = T := Real.exp_log hT_pos
      have hpoly : 4 * u < 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 := by
        have hid : 24 * (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 - 4 * u) =
            t ^ 4 + 14 * t ^ 3 + (159 / 2) * t ^ 2 + (251 / 2) * t + 329 / 16 := by
          dsimp [t]; ring
        have hpos : 0 < t ^ 4 + 14 * t ^ 3 + (159 / 2) * t ^ 2 + (251 / 2) * t + 329 / 16 := by
          positivity
        linarith only [hid, hpos]
      linarith only [hsum, hs_eq, hexp_u, hpoly]
    set x_val : ℝ := 4 * (N : ℝ) * Real.log T / T
    have hx_pos : 0 < x_val := div_pos (mul_pos (mul_pos (by norm_num) hN_pos) hlogT_pos) hT_pos
    have hx_lt_N : x_val < (N : ℝ) := by
      dsimp [x_val]
      rw [div_lt_iff₀ hT_pos]
      have hid : 4 * (N : ℝ) * Real.log T = (N : ℝ) * (4 * Real.log T) := by ring
      rw [hid]
      exact mul_lt_mul_of_pos_left h4logT_lt_T hN_pos
    have hjs_ge1 : 1 ≤ j_star := Nat.ceil_pos.mpr hx_pos
    have hjs_le_N : j_star ≤ N := Nat.ceil_le.mpr hx_lt_N.le
    have hmin_js : min N (max 1 j_star) = j_star := by
      rw [max_eq_right hjs_ge1, min_eq_right hjs_le_N]
    have hmin_NL : min N (max 1 L) = N := min_eq_left (le_trans hNL (le_max_right 1 L))
    have hpen_js_eq : qcLogDepthPenalty N j_star = (1 + Real.log (j_star : ℝ)) / (j_star : ℝ) := by
      unfold qcLogDepthPenalty; rw [hmin_js]
    have hpen_L_eq : qcLogDepthPenalty N L = (1 + Real.log (N : ℝ)) / (N : ℝ) := by
      unfold qcLogDepthPenalty; rw [hmin_NL]
    have hx_ge_10T : 140 ≤ x_val := by
      dsimp [x_val]
      rw [le_div_iff₀ hT_pos]
      have h10 : 10 * T ≤ 4 * (N : ℝ) * Real.log T := by
        nlinarith only [hT2_N, h52_lt_logT, hT14]
      linarith only [h10, hT14]
    have hjs_def : j_star = Nat.ceil x_val := rfl
    have hjs_lt_x1 : (j_star : ℝ) < x_val + 1 := by
      rw [hjs_def]
      exact Nat.ceil_lt_add_one hx_pos.le
    have hjs_ub : (j_star : ℝ) ≤ (141 / 140 : ℝ) * x_val := by
      linarith only [hjs_lt_x1, hx_ge_10T]
    have hjs_ge_x : x_val ≤ (j_star : ℝ) := by
      rw [hjs_def]
      exact Nat.le_ceil x_val
    have hjs_ge_NT : (N : ℝ) ≤ (j_star : ℝ) * T := by
      have h1 : (N : ℝ) / T ≤ x_val := by
        dsimp [x_val]
        refine div_le_div_of_nonneg_right ?_ hT_pos.le
        nlinarith only [hN_pos, h52_lt_logT]
      exact (div_le_iff₀ hT_pos).mp (le_trans h1 hjs_ge_x)
    have hN_le_js2 : (N : ℝ) ≤ (j_star : ℝ) ^ 2 := by
      have hsq : (N : ℝ) ^ 2 ≤ ((j_star : ℝ) * T) ^ 2 := pow_le_pow_left₀ hN_pos.le hjs_ge_NT 2
      have h2 : ((j_star : ℝ) * T) ^ 2 ≤ (j_star : ℝ) ^ 2 * (N : ℝ) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hT2_N (sq_nonneg _)
      rw [sq] at hsq
      exact le_of_mul_le_mul_right (le_trans hsq h2) hN_pos
    have hlog_js_lo : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log (j_star : ℝ) := by
      have hl := Real.log_le_log hN_pos hN_le_js2
      rw [Real.log_pow] at hl
      push_cast at hl
      linarith only [hl]
    have hnum_lo : (1 / 2 : ℝ) * (1 + Real.log (N : ℝ)) ≤ 1 + Real.log (j_star : ℝ) := by
      linarith only [hlog_js_lo]
    have hnum_nn : 0 ≤ (1 / 2 : ℝ) * (1 + Real.log (N : ℝ)) := by
      linarith only [Real.log_nonneg hN_ge1]
    have hjs_ge1_r : (1 : ℝ) ≤ (j_star : ℝ) := by exact_mod_cast hjs_ge1
    have hjs_pos_r : (0 : ℝ) < (j_star : ℝ) := by linarith only [hjs_ge1_r]
    have hpen_js_lo1 : (1 / 2 : ℝ) * (1 + Real.log (N : ℝ)) / ((141 / 140 : ℝ) * x_val) ≤
        qcLogDepthPenalty N j_star := by
      rw [hpen_js_eq]
      exact div_le_div₀ (by linarith only [hnum_nn, hnum_lo]) hnum_lo hjs_pos_r hjs_ub
    have hpen_js_id : (1 / 2 : ℝ) * (1 + Real.log (N : ℝ)) / ((141 / 140 : ℝ) * x_val) =
        (35 / 282 : ℝ) * (T / Real.log T) * qcLogDepthPenalty N L := by
      rw [hpen_L_eq]
      dsimp [x_val]
      field_simp [hN_pos.ne', hlogT_pos.ne', hT_pos.ne']; ring
    have hA_le : A ≤ (15 / 14 : ℝ) * (T / Real.log T) := by
      dsimp [A, qc5A]
      have h1T : 1 + T ≤ (15 / 14 : ℝ) * T := by linarith only [hT14]
      have hlog_le : Real.log T ≤ Real.log (Real.exp 1 + T) :=
        Real.log_le_log hT_pos (by linarith only [Real.exp_pos 1])
      have h1 : (1 + T) / Real.log (Real.exp 1 + T) ≤ ((15 / 14 : ℝ) * T) / Real.log T :=
        div_le_div₀ (by positivity) h1T hlogT_pos hlog_le
      linarith only [h1, (show ((15 / 14 : ℝ) * T) / Real.log T = (15 / 14 : ℝ) * (T / Real.log T) by ring)]
    have hA_nn : 0 ≤ A := by
      dsimp [A, qc5A]
      have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 + T) := log_exp1_add_ge_one hT_pos.le
      exact div_nonneg (by positivity) (by linarith only [hlog_ge1])
    have hf_nn : 0 ≤ qcLogDepthPenalty N L := by
      rw [hpen_L_eq]; exact div_nonneg (by linarith only [Real.log_nonneg hN_ge1]) hN_pos.le
    have hpen_js_lo : (1 / 17 : ℝ) * A * qcLogDepthPenalty N L ≤ qcLogDepthPenalty N j_star := by
      have h1 : (14 / 15 : ℝ) * A ≤ T / Real.log T := by linarith only [hA_le]
      have h2 : (49 / 423 : ℝ) * A ≤ (35 / 282 : ℝ) * (T / Real.log T) := by linarith only [h1]
      have h3 : (1 / 17 : ℝ) * A ≤ (35 / 282 : ℝ) * (T / Real.log T) := by linarith only [h2, hA_nn]
      have h4 := mul_le_mul_of_nonneg_right h3 hf_nn
      linarith only [h4, hpen_js_id, hpen_js_lo1]
    obtain ⟨j, _hjL, hj_eq⟩ := exists_qcOrderedQuarticB_minimizer L N δ Δ
    have hpen_nn : 0 ≤ qcLogDepthPenalty N j := by
      unfold qcLogDepthPenalty
      set lj : ℕ := min N (max 1 j)
      have hlj : (1 : ℝ) ≤ (lj : ℝ) := by exact_mod_cast le_min hN (le_max_left 1 j)
      exact div_nonneg (by linarith only [Real.log_nonneg hlj]) (by linarith only [hlj])
    by_cases hjj : j ≤ j_star
    · have hpen_cmp : qcLogDepthPenalty N j_star ≤ qcLogDepthPenalty N j :=
        qcLogDepthPenalty_antitone hN hjj
      have hsq_nn : 0 ≤ δ * (Δ (L - j)) ^ 2 := mul_nonneg hδ.le (sq_nonneg _)
      linarith only [hj_eq, hpen_js_lo, hpen_cmp, hsq_nn]
    · have hjs_lt_j : j_star ≤ j := (Nat.lt_of_not_ge hjj).le
      have hL_sub : L - j ≤ L - j_star := Nat.sub_le_sub_left hjs_lt_j L
      have hΔ_cmp : Δ (L - j_star) ≤ Δ (L - j) := hΔ_anti hL_sub
      have hsq_cmp : (Δ (L - j_star)) ^ 2 ≤ (Δ (L - j)) ^ 2 :=
        pow_le_pow_left₀ (hΔ_nn _) hΔ_cmp 2
      have hterm_cmp : δ * (Δ (L - j_star)) ^ 2 ≤ δ * (Δ (L - j)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_cmp hδ.le
      have hAf_nn : 0 ≤ A * qcLogDepthPenalty N L := mul_nonneg hA_nn hf_nn
      have h17_10 : (1 / 17 : ℝ) * A * qcLogDepthPenalty N L ≤ (1 / 10 : ℝ) * A * qcLogDepthPenalty N L := by
        have hid1 : (1 / 17 : ℝ) * A * qcLogDepthPenalty N L = (1 / 17 : ℝ) * (A * qcLogDepthPenalty N L) := by ring
        have hid2 : (1 / 10 : ℝ) * A * qcLogDepthPenalty N L = (1 / 10 : ℝ) * (A * qcLogDepthPenalty N L) := by ring
        linarith only [hAf_nn, hid1, hid2]
      linarith only [hj_eq, hpen_nn, hΔ_jump, hterm_cmp, h17_10]

end JointQuarticLawAndSchedulingGap

/-! ## Section 3: Zero-Reserve Transition, Gaussian Trimming & Binary Crossover (`ZR1`–`ZR5`) -/

section AllDeploymentReserveTransition

/-- Trimmed Gaussian proxy argument `Y(a, z) = a + max 0 (a - z)`. -/
noncomputable def zrY (a z : ℝ) : ℝ := a + max 0 (a - z)

/-- **ZR2**: Gaussian trimming at a moving probability `r ∈ [0, 1/8]`:
`(1) Q(a + b') ≥ c Q(a)` in the `Q(a) > r` sub-threshold regime via shifted-density
comparison `Q(a - b') ≥ exp(2 a b' - b'^2) Q(a)` and `a b' ≤ ln 2`;
`(2) Q(a r_j + v/(a r_j)) ≤ exp(-(r_j - 1/r_j)^2) Q(a + v/a)` geometric tail bound. -/
theorem zr2_trimmed_gaussian_proxy :
    (∀ (Q : ℝ → ℝ) (a b' r c_Q C_Q : ℝ),
      0 < c_Q → 0 < C_Q → 1 ≤ a → 0 ≤ b' → b' ≤ a → 0 ≤ r → r ≤ 1 / 8 →
      r < Q a → Q a ≤ Real.exp (-(a ^ 2)) / 2 →
      Q (a - b') - Q (a + b') = r →
      (∀ x y : ℝ, 0 ≤ x → x ≤ y → Q y ≤ Q x) →
      Real.exp (2 * a * b' - b' ^ 2) * Q a ≤ Q (a - b') →
      (∀ y ≥ 0, c_Q * Real.exp (-(y ^ 2)) / (1 + y) ≤ Q y ∧
        Q y ≤ C_Q * Real.exp (-(y ^ 2)) / (1 + y)) →
      a * b' ≤ Real.log 2 ∧
      (c_Q / (22 * C_Q)) * Q a ≤ Q (a + b')) ∧
    (∀ (Q : ℝ → ℝ) (a v : ℝ) (M : ℕ) (r_j : ℕ → ℝ),
      1 ≤ a → 0 ≤ v → v ≤ a ^ 2 →
      (∀ y ≥ 0, 0 ≤ Q y) →
      (∀ y x : ℝ, 0 ≤ x → x ≤ y → Q y ≤ Real.exp (x ^ 2 - y ^ 2) * Q x) →
      (∀ j ∈ Finset.Icc 1 (M / 2), 2 * (j : ℝ) / Real.pi ≤ r_j j ∧ r_j j ≤ (j : ℝ)) →
      (∀ j ∈ Finset.Icc 1 (M / 2), 1 ≤ r_j j) →
      ∀ j ∈ Finset.Icc 1 (M / 2),
        Q (a * r_j j + v / (a * r_j j)) ≤
          Real.exp (-((r_j j - 1 / r_j j) ^ 2)) * Q (a + v / a)) := by
  refine ⟨?_, ?_⟩
  · intro Q a b' r c_Q C_Q hcQ hCQ ha1 hb0 hba _hr0 _hr8 hrQ _hQa_ub hdiff hQ_mono hshift hQ_tail
    have hQa_pos : 0 < Q a := by
      have h1 := (hQ_tail a (by linarith)).1
      have h2 : 0 < Real.exp (-(a ^ 2)) := Real.exp_pos _
      have hnum : 0 < c_Q * Real.exp (-(a ^ 2)) / (1 + a) := div_pos (mul_pos hcQ h2) (by linarith)
      exact lt_of_lt_of_le hnum h1
    have hQab_le : Q (a + b') ≤ Q a := hQ_mono a (a + b') (by linarith) (by linarith)
    have hQamb_le : Q (a - b') ≤ 2 * Q a := by linarith
    have hexp_le_2 : Real.exp (2 * a * b' - b' ^ 2) ≤ 2 := by
      have h1 : Real.exp (2 * a * b' - b' ^ 2) * Q a ≤ 2 * Q a := le_trans hshift hQamb_le
      exact le_of_mul_le_mul_right h1 hQa_pos
    have hexp_ge_ab : a * b' ≤ 2 * a * b' - b' ^ 2 := by nlinarith
    have hab_log2 : a * b' ≤ Real.log 2 := by
      have h1 : Real.exp (a * b') ≤ Real.exp (2 * a * b' - b' ^ 2) := Real.exp_le_exp.mpr hexp_ge_ab
      have h2 : Real.exp (a * b') ≤ 2 := le_trans h1 hexp_le_2
      have h3 := Real.log_le_log (Real.exp_pos _) h2
      rwa [Real.log_exp] at h3
    have hlog2_lt1 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hb_le_1 : b' ≤ 1 := by nlinarith
    have h1ab_le : 1 + (a + b') ≤ 2 * (1 + a) := by linarith
    have hshift_exp : -((a + b') ^ 2) = -(a ^ 2) - (2 * a * b' + b' ^ 2) := by ring
    have hexp_lower : Real.exp (-(2 * Real.log 2 + 1)) * Real.exp (-(a ^ 2)) ≤
        Real.exp (-((a + b') ^ 2)) := by
      rw [hshift_exp, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : 2 * a * b' + b' ^ 2 ≤ 2 * Real.log 2 + 1 := by
        have hb2_le1 : b' ^ 2 ≤ 1 := by nlinarith
        linarith [hab_log2, hb2_le1]
      linarith
    have hexp_exact : Real.exp (2 * Real.log 2 + 1) < 11 := by
      have h1 : Real.exp (2 * Real.log 2 + 1) = Real.exp (Real.log 2) ^ 2 * Real.exp 1 := by
        rw [Real.exp_add, show 2 * Real.log 2 = Real.log 2 + Real.log 2 by ring, Real.exp_add]
        ring
      rw [h1, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      have he1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
      linarith
    have hinv_exp : (1 / 11 : ℝ) ≤ Real.exp (-(2 * Real.log 2 + 1)) := by
      rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]
      linarith
    have hQa_ub' := (hQ_tail a (by linarith)).2
    have hQab_lo' := (hQ_tail (a + b') (by linarith)).1
    have hdiv_1 : c_Q * Real.exp (-((a + b') ^ 2)) / (2 * (1 + a)) ≤
        c_Q * Real.exp (-((a + b') ^ 2)) / (1 + (a + b')) :=
      div_le_div_of_nonneg_left (mul_nonneg hcQ.le (Real.exp_pos _).le) (by linarith) h1ab_le
    have hQa_exp : Q a * (1 + a) / C_Q ≤ Real.exp (-(a ^ 2)) := by
      have h1 : Q a * (1 + a) ≤ C_Q * Real.exp (-(a ^ 2)) := by
        rwa [← le_div_iff₀ (by linarith : 0 < 1 + a)]
      rw [div_le_iff₀ hCQ]
      linarith
    have hstep : (c_Q / (22 * C_Q)) * Q a ≤ c_Q * Real.exp (-((a + b') ^ 2)) / (2 * (1 + a)) := by
      have h1 : (1 / 11 : ℝ) * Real.exp (-(a ^ 2)) ≤ Real.exp (-((a + b') ^ 2)) :=
        le_trans (mul_le_mul_of_nonneg_right hinv_exp (Real.exp_pos _).le) hexp_lower
      have h2 : (1 / 11 : ℝ) * (Q a * (1 + a) / C_Q) ≤ Real.exp (-((a + b') ^ 2)) :=
        le_trans (mul_le_mul_of_nonneg_left hQa_exp (by norm_num)) h1
      have h3 : c_Q * ((1 / 11 : ℝ) * (Q a * (1 + a) / C_Q)) / (2 * (1 + a)) ≤
          c_Q * Real.exp (-((a + b') ^ 2)) / (2 * (1 + a)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hcQ.le) (by linarith)
      have hid : c_Q * ((1 / 11 : ℝ) * (Q a * (1 + a) / C_Q)) / (2 * (1 + a)) =
          (c_Q / (22 * C_Q)) * Q a := by
        field_simp [hCQ.ne', (by linarith : 1 + a ≠ 0)]
        ring
      linarith
    exact ⟨hab_log2, le_trans hstep (le_trans hdiv_1 hQab_lo')⟩
  · intro Q a v M r_j ha1 hv0 hva hQ_nn hQ_shift _hr_bd hr1 j hj
    have hrj := hr1 j hj
    have ha_pos : 0 < a := by linarith
    have hx0 : 0 ≤ a + v / a := by positivity
    have hxy : a + v / a ≤ a * r_j j + v / (a * r_j j) := by
      have hid : (a * r_j j + v / (a * r_j j)) - (a + v / a) =
          (r_j j - 1) * (a - v / (a * r_j j)) := by
        field_simp [ha_pos.ne', (by linarith : r_j j ≠ 0)]; ring
      have hsec : 0 ≤ a - v / (a * r_j j) := by
        have h1 : v / (a * r_j j) ≤ a ^ 2 / (a * 1) :=
          div_le_div₀ (sq_nonneg a) hva (mul_pos ha_pos zero_lt_one) (by nlinarith [ha_pos, hrj])
        have h2 : a ^ 2 / (a * 1) = a := by
          rw [mul_one, sq, mul_div_cancel_right₀ a ha_pos.ne']
        linarith
      have hmul := mul_nonneg (by linarith : 0 ≤ r_j j - 1) hsec
      linarith
    have hsq_diff : (r_j j - 1 / r_j j) ^ 2 ≤
        (a * r_j j + v / (a * r_j j)) ^ 2 - (a + v / a) ^ 2 := by
      have hid : (a * r_j j + v / (a * r_j j)) ^ 2 - (a + v / a) ^ 2 =
          (a ^ 2 - v ^ 2 / (a ^ 2 * (r_j j) ^ 2)) * ((r_j j) ^ 2 - 1) := by
        field_simp [ha_pos.ne', (by linarith : r_j j ≠ 0)]; ring
      have h1 : 1 ≤ a ^ 2 := by nlinarith
      have h2 : (r_j j - 1 / r_j j) ^ 2 = ((r_j j) ^ 2 - 1) * (1 - 1 / (r_j j) ^ 2) := by
        field_simp [(by linarith : r_j j ≠ 0)]
      have h3 : 1 - 1 / (r_j j) ^ 2 ≤ a ^ 2 - v ^ 2 / (a ^ 2 * (r_j j) ^ 2) := by
        have hv_rat : v ^ 2 / (a ^ 2 * (r_j j) ^ 2) ≤ a ^ 2 / (r_j j) ^ 2 := by
          have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha_pos
          have hr2_pos : 0 < (r_j j) ^ 2 := sq_pos_of_pos (by linarith)
          rw [div_le_div_iff₀ (mul_pos ha2_pos hr2_pos) hr2_pos]
          have hsq := pow_le_pow_left₀ hv0 hva 2
          have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg (r_j j))
          have hid1 : (a ^ 2) ^ 2 * (r_j j) ^ 2 = a ^ 2 * (a ^ 2 * (r_j j) ^ 2) := by ring
          linarith [hmul, hid1]
        have hdiv1 : 1 / (r_j j) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
        have h4 : a ^ 2 * (1 - 1 / (r_j j) ^ 2) ≤ a ^ 2 - v ^ 2 / (a ^ 2 * (r_j j) ^ 2) := by
          have heq : a ^ 2 * (1 - 1 / (r_j j) ^ 2) = a ^ 2 - a ^ 2 / (r_j j) ^ 2 := by ring
          linarith
        have h5 : 1 * (1 - 1 / (r_j j) ^ 2) ≤ a ^ 2 * (1 - 1 / (r_j j) ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
        linarith
      have hr2_nn : 0 ≤ (r_j j) ^ 2 - 1 := by nlinarith
      have hprod := mul_le_mul_of_nonneg_left h3 hr2_nn
      linarith
    have hq := hQ_shift (a * r_j j + v / (a * r_j j)) (a + v / a) hx0 hxy
    have hexp := Real.exp_le_exp.mpr (by linarith :
      (a + v / a) ^ 2 - (a * r_j j + v / (a * r_j j)) ^ 2 ≤ -((r_j j - 1 / r_j j) ^ 2))
    exact le_trans hq (mul_le_mul_of_nonneg_right hexp (hQ_nn _ hx0))

/-- **ZR2a**: Depth-halving probability absorption (`W'_{r'}(P') ≲ Δ(L) + W_r(P)` for
`P = L - j`, `P' = L - ⌊j/2⌋`, `0 ≤ r, r' ≤ 1/8`, `r ≤ 40 r'`):
shifted-quantile gap `z_1 - z_0' ≤ ln(4 r / r') / (z_1 + z_0')` yields uniform tail absorption
and `f_n(⌊j/2⌋) ≤ 3 f_n(j)`. -/
theorem zr2a_depth_halving_absorption :
    (∀ (Q : ℝ → ℝ) (A a a' z₁ z₀' r r' c_Q C_Q : ℝ),
      0 < c_Q → 0 < C_Q → 2 < A → A / Real.sqrt 2 ≤ a' → a' ≤ A → 0 ≤ a → a ≤ a' → a ≤ A →
      0 < r → r ≤ 1 / 8 → 0 < r' → r' ≤ 1 / 8 → r ≤ 40 * r' → r' < 4 * r →
      0 < z₀' → z₀' < z₁ →
      z₁ - z₀' ≤ Real.log (4 * r / r') / (z₁ + z₀') →
      (∀ y x : ℝ, 0 ≤ x → x ≤ y → Q y ≤ Real.exp (x ^ 2 - y ^ 2) * Q x) →
      (∀ y ≥ 0, c_Q * Real.exp (-(y ^ 2)) / (1 + y) ≤ Q y ∧
        Q y ≤ C_Q * Real.exp (-(y ^ 2)) / (1 + y)) →
      2 * a' - z₁ < A →
        (Real.sqrt 2 - 1) * A < z₁ ∧
        min A (zrY a z₀') - Real.log 160 / ((Real.sqrt 2 - 1) * A) ≤ zrY a' z₁ ∧
        (Real.sqrt 2 - 1) ^ 2 ≤ 1 / 4 ∧
        ∃ C_abs : ℝ, 0 < C_abs ∧
          Q (zrY a' z₁) ≤ C_abs * (Q A + Q (min A (zrY a z₀')))) ∧
    (∀ (n j : ℕ), 1 ≤ n → 4 ≤ j →
      qcLogDepthPenalty n (j / 2) ≤ 3 * qcLogDepthPenalty n j) := by
  refine ⟨?_, ?_⟩
  · intro Q A a a' z₁ z₀' r r' c_Q C_Q hcQ hCQ hA ha' _ha'A ha0 haa' _haA hr _hr8 hr' _hr'8 hr40 _hr4r'
      hz0' _hz01 hz_gap hQ_shift hQ_tail hsmall
    have hsqrt2_gt1 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt2_sub_pos : 0 < Real.sqrt 2 - 1 := by linarith
    have hz1_gt : (Real.sqrt 2 - 1) * A < z₁ := by
      have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := by linarith
      have hsqrt2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have h2a' : Real.sqrt 2 * A ≤ 2 * a' := by
        have h1 : Real.sqrt 2 * A = 2 * (A / Real.sqrt 2) := by
          rw [← mul_div_assoc, eq_div_iff hsqrt2_pos.ne', mul_right_comm, hsqrt2_sq]
        linarith
      linarith
    have hr_ratio : 4 * r / r' ≤ 160 := by
      rw [div_le_iff₀ hr']; linarith
    have hlog_le : Real.log (4 * r / r') ≤ Real.log 160 :=
      Real.log_le_log (div_pos (by linarith) hr') hr_ratio
    have hgap_ub : z₁ - z₀' ≤ Real.log 160 / ((Real.sqrt 2 - 1) * A) := by
      have h1 : z₁ - z₀' ≤ Real.log 160 / (z₁ + z₀') :=
        le_trans hz_gap (div_le_div_of_nonneg_right hlog_le (by linarith))
      have h2 : Real.log 160 / (z₁ + z₀') ≤ Real.log 160 / ((Real.sqrt 2 - 1) * A) :=
        div_le_div_of_nonneg_left (Real.log_nonneg (by linarith : (1 : ℝ) ≤ 160))
          (by positivity) (by linarith)
      linarith
    have hy_comp : min A (zrY a z₀') - Real.log 160 / ((Real.sqrt 2 - 1) * A) ≤ zrY a' z₁ := by
      set eps0 : ℝ := Real.log 160 / ((Real.sqrt 2 - 1) * A)
      have heps0_nn : 0 ≤ eps0 := div_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
      have hmax_le : max 0 (a - z₀') - eps0 ≤ max 0 (a' - z₁) := by
        by_cases hsign : a ≤ z₀'
        · have hleft : max 0 (a - z₀') = 0 := max_eq_left (by linarith)
          rw [hleft]
          exact le_trans (by linarith) (le_max_left 0 (a' - z₁))
        · have hleft : max 0 (a - z₀') = a - z₀' := max_eq_right (by linarith)
          rw [hleft]
          exact le_trans (by linarith) (le_max_right 0 (a' - z₁))
      have hzr_le : zrY a z₀' - eps0 ≤ zrY a' z₁ := by
        unfold zrY
        linarith
      exact le_trans (sub_le_sub_right (min_le_right A (zrY a z₀')) eps0) hzr_le
    have hc_prod : (Real.sqrt 2 - 1) ^ 2 ≤ 1 / 4 := by
      have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by norm_num, by norm_num⟩
      nlinarith
    refine ⟨hz1_gt, hy_comp, hc_prod, ?_⟩
    set M_old : ℝ := min A (zrY a z₀')
    set y_new : ℝ := zrY a' z₁
    have hM_nn : 0 ≤ M_old := le_min (by linarith) (add_nonneg ha0 (le_max_left 0 (a - z₀')))
    have hM_le_A : M_old ≤ A := min_le_left _ _
    set eps : ℝ := Real.log 160 / ((Real.sqrt 2 - 1) * A)
    have heps_nn : 0 ≤ eps := by
      dsimp [eps]
      exact div_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
    have hy_ge : M_old - eps ≤ y_new := hy_comp
    by_cases hy_nn : M_old ≤ eps
    · -- Then `M_old ≤ eps`, so `M_old * A` is bounded by `log 160 / (√2 - 1)`, and `Q(M_old) ≥ c_Q * exp(-eps^2)/(1+eps)` is bounded away from 0!
      have hy_ge0 : 0 ≤ y_new := add_nonneg (by linarith) (le_max_left 0 (a' - z₁))
      have hQy_le : Q y_new ≤ C_Q * Real.exp (-(0 : ℝ) ^ 2) / (1 + 0) :=
        (hQ_tail y_new hy_ge0).2.trans (by
          have h1 : Real.exp (-(y_new ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y_new])
          have h2 : 1 ≤ 1 + y_new := by linarith
          have h3 : C_Q * Real.exp (-(y_new ^ 2)) / (1 + y_new) ≤ C_Q * 1 / 1 :=
            div_le_div₀ (by positivity) (by nlinarith) zero_lt_one h2
          simpa using h3)
      have hQM_lo : c_Q * Real.exp (-(eps ^ 2)) / (1 + eps) ≤ Q M_old := by
        have h1 := (hQ_tail M_old hM_nn).1
        have h2 : Real.exp (-(eps ^ 2)) ≤ Real.exp (-(M_old ^ 2)) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg M_old, sq_nonneg eps])
        have h3 : 1 + M_old ≤ 1 + eps := by linarith
        exact le_trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h2 hcQ.le)
          (by linarith) h3) h1
      have hQM_pos : 0 < c_Q * Real.exp (-(eps ^ 2)) / (1 + eps) := by positivity
      refine ⟨(C_Q + 1) / (c_Q * Real.exp (-(eps ^ 2)) / (1 + eps)), by positivity, ?_⟩
      have hQA_nn : 0 ≤ Q A := by
        have h := (hQ_tail A (by linarith)).1
        exact le_trans (div_nonneg (mul_nonneg hcQ.le (Real.exp_pos _).le) (by linarith)) h
      have hratio : Q y_new ≤ ((C_Q + 1) / (c_Q * Real.exp (-(eps ^ 2)) / (1 + eps))) * Q M_old := by
        have h1 : Q y_new ≤ C_Q := by simpa using hQy_le
        have h2 : C_Q ≤ ((C_Q + 1) / (c_Q * Real.exp (-(eps ^ 2)) / (1 + eps))) *
            (c_Q * Real.exp (-(eps ^ 2)) / (1 + eps)) := by
          rw [div_mul_cancel₀ _ hQM_pos.ne']; linarith
        have h3 : ((C_Q + 1) / (c_Q * Real.exp (-(eps ^ 2)) / (1 + eps))) *
            (c_Q * Real.exp (-(eps ^ 2)) / (1 + eps)) ≤
            ((C_Q + 1) / (c_Q * Real.exp (-(eps ^ 2)) / (1 + eps))) * Q M_old :=
          mul_le_mul_of_nonneg_left hQM_lo (by positivity)
        linarith
      linarith [hratio, mul_nonneg (by positivity : 0 ≤ (C_Q + 1) / (c_Q * Real.exp (-(eps ^ 2)) / (1 + eps))) hQA_nn]
    · have hM_gt_eps : eps < M_old := lt_of_not_ge hy_nn
      have hy_ge_diff : 0 ≤ M_old - eps := by linarith
      have hQ_m : Q y_new ≤ Q (M_old - eps) := by
        have h1 := hQ_shift y_new (M_old - eps) hy_ge_diff hy_ge
        have h2 : Real.exp ((M_old - eps) ^ 2 - y_new ^ 2) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          nlinarith
        have h3 : 0 ≤ Q (M_old - eps) := by
          have h := (hQ_tail _ hy_ge_diff).1
          exact le_trans (div_nonneg (mul_nonneg hcQ.le (Real.exp_pos _).le) (by linarith)) h
        exact le_trans h1 (mul_le_of_le_one_left h3 h2)
      have hMeps_ub : Q (M_old - eps) ≤ C_Q * Real.exp (-((M_old - eps) ^ 2)) / (1 + (M_old - eps)) :=
        (hQ_tail _ hy_ge_diff).2
      have hM_lo : c_Q * Real.exp (-(M_old ^ 2)) / (1 + M_old) ≤ Q M_old :=
        (hQ_tail M_old hM_nn).1
      have hdiff_exp : -((M_old - eps) ^ 2) ≤ -(M_old ^ 2) + 2 * M_old * eps := by
        nlinarith [sq_nonneg eps]
      have h2Meps : 2 * M_old * eps ≤ 2 * (Real.log 160 / (Real.sqrt 2 - 1)) := by
        dsimp [eps]
        have h1 : 2 * M_old * (Real.log 160 / ((Real.sqrt 2 - 1) * A)) =
            2 * (M_old / A) * (Real.log 160 / (Real.sqrt 2 - 1)) := by
          field_simp [hsqrt2_sub_pos.ne', (by linarith : A ≠ 0)]
        rw [h1]
        have hMA : M_old / A ≤ 1 := by rw [div_le_one (by linarith)]; exact hM_le_A
        have hr_nn : 0 ≤ Real.log 160 / (Real.sqrt 2 - 1) := div_nonneg (Real.log_nonneg (by norm_num)) hsqrt2_sub_pos.le
        have h2 : 2 * (M_old / A) ≤ 2 := by linarith
        exact mul_le_mul_of_nonneg_right h2 hr_nn
      set B_exp : ℝ := Real.exp (2 * (Real.log 160 / (Real.sqrt 2 - 1)))
      have hexp_bound : Real.exp (-((M_old - eps) ^ 2)) ≤ B_exp * Real.exp (-(M_old ^ 2)) := by
        have h1 : -((M_old - eps) ^ 2) ≤ 2 * (Real.log 160 / (Real.sqrt 2 - 1)) + -(M_old ^ 2) := by
          linarith
        have h2 := Real.exp_le_exp.mpr h1
        rw [Real.exp_add] at h2
        exact h2
      have hden_ratio : 1 + M_old ≤ (1 + eps) * (1 + (M_old - eps)) := by
        have hmul : 0 ≤ eps * (M_old - eps) := mul_nonneg heps_nn (sub_nonneg.mpr hM_gt_eps.le)
        have hid : (1 + eps) * (1 + (M_old - eps)) = 1 + M_old + eps * (M_old - eps) := by ring
        linarith only [hmul, hid]
      have hQA_nn : 0 ≤ Q A := by
        have h := (hQ_tail A (by linarith only [hA])).1
        exact le_trans (div_nonneg (mul_nonneg hcQ.le (Real.exp_pos _).le) (by linarith only [hA])) h
      set C_res : ℝ := (C_Q * B_exp * (1 + eps)) / c_Q
      have hCres_pos : 0 < C_res :=
        div_pos (mul_pos (mul_pos hCQ (Real.exp_pos _)) (by linarith only [heps_nn])) hcQ
      refine ⟨C_res, hCres_pos, ?_⟩
      have hcomb : Q (M_old - eps) ≤ C_res * Q M_old := by
        have h1 : C_Q * Real.exp (-((M_old - eps) ^ 2)) / (1 + (M_old - eps)) ≤
            C_Q * (B_exp * Real.exp (-(M_old ^ 2))) / (1 + (M_old - eps)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_bound hCQ.le)
            (by linarith only [hy_ge_diff])
        have h2 : C_Q * (B_exp * Real.exp (-(M_old ^ 2))) / (1 + (M_old - eps)) ≤
            C_Q * B_exp * (1 + eps) * Real.exp (-(M_old ^ 2)) / (1 + M_old) := by
          rw [div_le_div_iff₀ (by linarith only [hy_ge_diff]) (by linarith only [hM_nn])]
          have hnn : 0 ≤ C_Q * B_exp * Real.exp (-(M_old ^ 2)) :=
            mul_nonneg (mul_nonneg hCQ.le (Real.exp_pos _).le) (Real.exp_pos _).le
          have hm := mul_le_mul_of_nonneg_left hden_ratio hnn
          have hid1 : C_Q * (B_exp * Real.exp (-(M_old ^ 2))) * (1 + M_old) =
              C_Q * B_exp * Real.exp (-(M_old ^ 2)) * (1 + M_old) := by ring
          have hid2 : C_Q * B_exp * (1 + eps) * Real.exp (-(M_old ^ 2)) * (1 + (M_old - eps)) =
              C_Q * B_exp * Real.exp (-(M_old ^ 2)) * ((1 + eps) * (1 + (M_old - eps))) := by ring
          linarith only [hm, hid1, hid2]
        have h3 : C_Q * B_exp * (1 + eps) * Real.exp (-(M_old ^ 2)) / (1 + M_old) =
            C_res * (c_Q * Real.exp (-(M_old ^ 2)) / (1 + M_old)) := by
          dsimp [C_res]
          field_simp [hcQ.ne', (by linarith only [hM_nn] : 1 + M_old ≠ 0)]
        have h4 : C_res * (c_Q * Real.exp (-(M_old ^ 2)) / (1 + M_old)) ≤ C_res * Q M_old :=
          mul_le_mul_of_nonneg_left hM_lo hCres_pos.le
        linarith only [hMeps_ub, h1, h2, h3, h4]
      have hCA_nn : 0 ≤ C_res * Q A := mul_nonneg hCres_pos.le hQA_nn
      linarith only [hQ_m, hcomb, hCA_nn]
  · intro n j hn hj
    unfold qcLogDepthPenalty
    set l1 : ℕ := min n (max 1 (j / 2))
    set l2 : ℕ := min n (max 1 j)
    have hl1_pos : (0 : ℝ) < (l1 : ℝ) := by
      have : 1 ≤ l1 := le_min hn (le_max_left 1 _); exact_mod_cast this
    have hl2_pos : (0 : ℝ) < (l2 : ℝ) := by
      have : 1 ≤ l2 := le_min hn (le_max_left 1 _); exact_mod_cast this
    have hl12 : l1 ≤ l2 := by
      have hdiv : j / 2 ≤ j := Nat.div_le_self j 2
      exact le_min (min_le_left _ _) (le_trans (min_le_right _ _) (max_le (le_max_left _ _) (le_trans hdiv (le_max_right _ _))))
    have hlog_le : Real.log (l1 : ℝ) ≤ Real.log (l2 : ℝ) :=
      Real.log_le_log hl1_pos (by exact_mod_cast hl12)
    have h3l1 : l2 ≤ 3 * l1 := by
      dsimp [l1, l2]
      have hj2 : j ≤ 3 * (j / 2) := by omega
      by_cases hnj : n ≤ max 1 j
      · by_cases hnj2 : n ≤ max 1 (j / 2)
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
      have hl2_1 : (1 : ℝ) ≤ (l2 : ℝ) := by exact_mod_cast le_min hn (le_max_left 1 j)
      linarith [Real.log_nonneg hl2_1]
    have h1 : 1 + Real.log (l1 : ℝ) ≤ 1 + Real.log (l2 : ℝ) := by linarith
    exact le_trans h1 (le_mul_of_one_le_right hlog2_nn hratio)

private lemma zr3_binKL_eq (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    binKL p q = -binEnt p - p * Real.log q - (1 - p) * Real.log (1 - q) := by
  unfold binKL binEnt
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have ht1 : p * Real.log (p / q) = p * Real.log p - p * Real.log q := by
    rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · simp
    · rw [Real.log_div hp_pos.ne' hq0.ne']; ring
  have ht2 : (1 - p) * Real.log ((1 - p) / (1 - q)) =
      (1 - p) * Real.log (1 - p) - (1 - p) * Real.log (1 - q) := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hp1) with h1p0 | h1p_pos
    · have hp_eq : p = 1 := by linarith
      rw [hp_eq]; simp
    · rw [Real.log_div h1p_pos.ne' h1q.ne']; ring
  rw [ht1, ht2]; ring

/-- **ZR3**: Conditional bank margin retaining nonnegative endpoint binary-KL slack:
`s ≥ L_+ / (2n) + ln((1-q)/q) (q - D_n^+) + E_2 / 32`, `s ≳ ϑ + (a_K^2 - z^2)_+`,
`g_+ ≥ E[(b')^2 R_P]`, and `g_+ ≥ (U - u) + E[(b' - λ)_+^2]`. -/
theorem zr3_conditional_bank_margin
    {Ω : Type*} [Fintype Ω] (dist : FinDist Ω)
    (e_err b' R_P : Ω → ℝ)
    (he : ∀ ω, e_err ω ∈ Set.Icc (0 : ℝ) 1)
    (hb' : ∀ ω, 0 ≤ b' ω)
    (hRP : ∀ ω, R_P ω ∈ Set.Icc (0 : ℝ) 1)
    (q D_n_plus L_plus n E_2 s g_plus u U lam : ℝ)
    (hq0 : 0 < q) (hq1 : q ≤ 0.068) (hE2_nn : 0 ≤ E_2) (hs_nn : 0 ≤ s)
    (hlam : 0 ≤ lam)
    (hD_eq : ∑ ω, dist.prob ω * e_err ω = D_n_plus)
    (hKL_ub : ∑ ω, dist.prob ω * binKL (e_err ω) q ≤ L_plus / (2 * n))
    (hEnt_margin : binEnt q - ∑ ω, dist.prob ω * binEnt (e_err ω) + E_2 / 32 ≤ s)
    (hU_ge : ∑ ω, dist.prob ω * (b' ω) ^ 2 ≤ U)
    (hu_le : u ≤ ∑ ω, dist.prob ω * ((1 - R_P ω) * clippedQuadGain lam (b' ω)))
    (hUg : U - u ≤ g_plus) :
    binKL D_n_plus q ≤ L_plus / (2 * n) ∧
    binKL D_n_plus q + Real.log ((1 - q) / q) * (q - D_n_plus) + E_2 / 32 ≤ s ∧
    q - s ≤ D_n_plus ∧
    ∑ ω, dist.prob ω * ((b' ω) ^ 2 * R_P ω) ≤ g_plus ∧
    ∑ ω, dist.prob ω * (max 0 (b' ω - lam)) ^ 2 ≤ g_plus ∧
    (U - ∑ ω, dist.prob ω * (b' ω) ^ 2) +
      ∑ ω, dist.prob ω * ((b' ω) ^ 2 * R_P ω) +
      ∑ ω, dist.prob ω * ((1 - R_P ω) * (max 0 (b' ω - lam)) ^ 2) ≤ g_plus := by
  have hD_mem : D_n_plus ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← hD_eq]
    exact ⟨Finset.sum_nonneg (fun ω _ => mul_nonneg (dist.nonneg ω) (he ω).1),
      by
        have h1 : ∑ ω : Ω, dist.prob ω * e_err ω ≤ ∑ ω : Ω, dist.prob ω * 1 :=
          Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (he ω).2 (dist.nonneg ω))
        simpa [dist.sum_one] using h1⟩
  have hjen := jensen_finset_concave binEnt_concaveOn Finset.univ dist.prob e_err
    (fun ω _ => dist.nonneg ω) dist.sum_one (fun ω _ => he ω)
  rw [hD_eq] at hjen
  have hq_lt1 : q < 1 := by linarith only [hq1]
  have hbinKL_le : binKL D_n_plus q ≤ L_plus / (2 * n) := by
    have hkl_eq : ∑ ω : Ω, dist.prob ω * binKL (e_err ω) q =
        -(∑ ω : Ω, dist.prob ω * binEnt (e_err ω)) -
          D_n_plus * Real.log q - (1 - D_n_plus) * Real.log (1 - q) := by
      have hpt : ∀ ω : Ω, dist.prob ω * binKL (e_err ω) q =
          -(dist.prob ω * binEnt (e_err ω)) - (dist.prob ω * e_err ω) * Real.log q -
            (dist.prob ω - dist.prob ω * e_err ω) * Real.log (1 - q) := fun ω => by
        rw [zr3_binKL_eq (e_err ω) q (he ω).1 (he ω).2 hq0 hq_lt1]
        ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
      rw [Finset.sum_sub_distrib, dist.sum_one, hD_eq]
    have hkl_D : binKL D_n_plus q = -binEnt D_n_plus - D_n_plus * Real.log q - (1 - D_n_plus) * Real.log (1 - q) :=
      zr3_binKL_eq D_n_plus q hD_mem.1 hD_mem.2 hq0 hq_lt1
    linarith only [hjen, hkl_eq, hkl_D, hKL_ub]
  have hkl_ent_id : binKL D_n_plus q + Real.log ((1 - q) / q) * (q - D_n_plus) =
      binEnt q - binEnt D_n_plus := by
    have hkl_D := zr3_binKL_eq D_n_plus q hD_mem.1 hD_mem.2 hq0 hq_lt1
    have hlog_div : Real.log ((1 - q) / q) = Real.log (1 - q) - Real.log q :=
      Real.log_div (by linarith only [hq1]) hq0.ne'
    rw [hkl_D, hlog_div]
    unfold binEnt
    ring
  have hs_kl_lin : binKL D_n_plus q + Real.log ((1 - q) / q) * (q - D_n_plus) + E_2 / 32 ≤ s := by
    linarith only [hjen, hkl_ent_id, hEnt_margin]
  have hq_sub_s : q - s ≤ D_n_plus := by
    by_cases hqD : q ≤ D_n_plus
    · linarith only [hqD, hs_nn]
    · have hDq : D_n_plus < q := lt_of_not_ge hqD
      have hkl_nn : 0 ≤ binKL D_n_plus q := by
        have h2 := binKL_ge_two_sq_of_mem_Icc hD_mem.1 hD_mem.2 hq0 hq_lt1
        nlinarith only [h2]
      have hlin_le : Real.log ((1 - q) / q) * (q - D_n_plus) ≤ s := by
        linarith only [hs_kl_lin, hkl_nn, hE2_nn]
      have hlog_gt1 : 1 ≤ Real.log ((1 - q) / q) := by
        have he_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        have hrat : Real.exp 1 ≤ (1 - q) / q := by
          rw [le_div_iff₀ hq0]
          nlinarith only [he_lt3, hq0, hq1]
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log ((1 - q) / q) := Real.log_le_log (Real.exp_pos 1) hrat
      have h1 : q - D_n_plus ≤ Real.log ((1 - q) / q) * (q - D_n_plus) := by
        have hm := mul_le_mul_of_nonneg_right hlog_gt1 (by linarith only [hDq])
        rw [one_mul] at hm
        exact hm
      linarith only [h1, hlin_le]
  have hpt_decomp : ∀ ω : Ω,
      dist.prob ω * (b' ω) ^ 2 - dist.prob ω * ((1 - R_P ω) * clippedQuadGain lam (b' ω)) =
        dist.prob ω * ((b' ω) ^ 2 * R_P ω) +
          dist.prob ω * ((1 - R_P ω) * (max 0 (b' ω - lam)) ^ 2) := by
    intro ω
    have hcg := (clippedQuadGain_eq_and_diff hlam (hb' ω) le_rfl).1
    rw [hcg]
    ring
  have hsum_decomp : (∑ ω, dist.prob ω * (b' ω) ^ 2) -
      ∑ ω, dist.prob ω * ((1 - R_P ω) * clippedQuadGain lam (b' ω)) =
      ∑ ω, dist.prob ω * ((b' ω) ^ 2 * R_P ω) +
        ∑ ω, dist.prob ω * ((1 - R_P ω) * (max 0 (b' ω - lam)) ^ 2) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun ω _ => hpt_decomp ω)
  have hsum_rad_tot : (U - ∑ ω, dist.prob ω * (b' ω) ^ 2) +
      ∑ ω, dist.prob ω * ((b' ω) ^ 2 * R_P ω) +
      ∑ ω, dist.prob ω * ((1 - R_P ω) * (max 0 (b' ω - lam)) ^ 2) ≤ g_plus := by
    linarith only [hsum_decomp, hU_ge, hu_le, hUg]
  have hU_slack_nn : 0 ≤ U - ∑ ω, dist.prob ω * (b' ω) ^ 2 := sub_nonneg.mpr hU_ge
  have hrem_nn : 0 ≤ ∑ ω, dist.prob ω * ((1 - R_P ω) * (max 0 (b' ω - lam)) ^ 2) :=
    Finset.sum_nonneg (fun ω _ => mul_nonneg (dist.nonneg ω)
      (mul_nonneg (sub_nonneg.mpr (hRP ω).2) (sq_nonneg _)))
  have hRP_le : ∑ ω, dist.prob ω * ((b' ω) ^ 2 * R_P ω) ≤ g_plus := by
    linarith only [hsum_rad_tot, hU_slack_nn, hrem_nn]
  have hquad_le : ∑ ω, dist.prob ω * (max 0 (b' ω - lam)) ^ 2 ≤ g_plus := by
    have hpt_le : ∀ ω : Ω, dist.prob ω * (max 0 (b' ω - lam)) ^ 2 ≤
        dist.prob ω * ((b' ω) ^ 2 * R_P ω) +
          dist.prob ω * ((1 - R_P ω) * (max 0 (b' ω - lam)) ^ 2) := by
      intro ω
      have hmax_le : max 0 (b' ω - lam) ≤ b' ω := max_le (hb' ω) (by linarith only [hlam])
      have hsq_le : (max 0 (b' ω - lam)) ^ 2 ≤ (b' ω) ^ 2 :=
        pow_le_pow_left₀ (le_max_left _ _) hmax_le 2
      have h1 : (max 0 (b' ω - lam)) ^ 2 * R_P ω ≤ (b' ω) ^ 2 * R_P ω :=
        mul_le_mul_of_nonneg_right hsq_le (hRP ω).1
      have h2 : (max 0 (b' ω - lam)) ^ 2 =
          (max 0 (b' ω - lam)) ^ 2 * R_P ω + (1 - R_P ω) * (max 0 (b' ω - lam)) ^ 2 := by ring
      have h3 : (max 0 (b' ω - lam)) ^ 2 ≤
          (b' ω) ^ 2 * R_P ω + (1 - R_P ω) * (max 0 (b' ω - lam)) ^ 2 := by
        linarith only [h1, h2]
      have hm := mul_le_mul_of_nonneg_left h3 (dist.nonneg ω)
      linarith only [hm, (show dist.prob ω * ((b' ω) ^ 2 * R_P ω + (1 - R_P ω) * (max 0 (b' ω - lam)) ^ 2) =
        dist.prob ω * ((b' ω) ^ 2 * R_P ω) + dist.prob ω * ((1 - R_P ω) * (max 0 (b' ω - lam)) ^ 2) by ring)]
    have hs := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hpt_le ω)
    rw [Finset.sum_add_distrib] at hs
    linarith only [hs, hsum_rad_tot, hU_slack_nn]
  exact ⟨hbinKL_le, hs_kl_lin, hq_sub_s, hRP_le, hquad_le, hsum_rad_tot⟩

/-- **ZR3a**: Linear pilot-path exception budget (`D(π) ≥ q - 16 s` and `Pr(D(Π) > e_* - .01) ≤ 40 (h + 16 s)`):
proves zero full-panel gain for well-margined bits `e ≤ 1/5` via explicit 4:1 likelihood ratio
monotonicity `min(e r₁, (1 - e) r₀) + min(e(1 - r₁), (1 - e)(1 - r₀)) = e`, combined with Pinsker's
inequality on `{e > 1/5}` and Markov's inequality on `D(Π) - (q - 16 s)`. -/
theorem zr3a_pilot_path_exception_budget :
    (∀ e r₀ r₁ : ℝ, 0 ≤ e → e ≤ 1 / 5 → 1 / 5 ≤ r₀ → r₀ ≤ 4 / 5 →
      1 / 5 ≤ r₁ → r₁ ≤ 4 / 5 → (1 - r₁) / (1 - r₀) ≤ 4 → r₁ / r₀ ≤ 4 →
      min (e * r₁) ((1 - e) * r₀) + min (e * (1 - r₁)) ((1 - e) * (1 - r₀)) = e) ∧
    (∀ {Ω : Type*} [Fintype Ω] (dist : FinDist Ω)
      (e_err : Ω → ℝ), (∀ ω, e_err ω ∈ Set.Icc (0 : ℝ) 1) → ∀ (q s D_pi : ℝ),
      0 < q → q ≤ 0.068 → 0 ≤ s →
      (∑ ω, dist.prob ω * binKL (e_err ω) q ≤ s) →
      (q - s ≤ ∑ ω, dist.prob ω * e_err ω) →
      ((∑ ω, dist.prob ω * e_err ω) - (1 / 2 : ℝ) * (∑ ω : Ω with 1 / 5 < e_err ω, dist.prob ω) ≤ D_pi) →
      (1 / 2 : ℝ) * (∑ ω : Ω with 1 / 5 < e_err ω, dist.prob ω) ≤ 15 * s ∧
      q - 16 * s ≤ D_pi) ∧
    (∀ {ΩP : Type*} [Fintype ΩP] (distP : FinDist ΩP)
      (D_of : ΩP → ℝ) (q e_star h s : ℝ),
      0.025 ≤ e_star - 0.01 - q → 0 ≤ s →
      (∀ π, q - 16 * s ≤ D_of π) →
      (∑ π, distP.prob π * D_of π ≤ q + h) →
      ∑ π : ΩP with e_star - 0.01 < D_of π, distP.prob π ≤ 40 * (h + 16 * s)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e r₀ r₁ he0 he5 _hr0_lo hr0_hi hr1_lo hr1_hi hrat1 hrat2
    have h1me : 4 / 5 ≤ 1 - e := by linarith
    have he_le1 : e * r₁ ≤ (1 - e) * r₀ := by
      have h0 : 0 < r₀ := by linarith
      have h1 : r₁ ≤ 4 * r₀ := (div_le_iff₀ h0).mp hrat2
      have h2 : e * r₁ ≤ e * (4 * r₀) := mul_le_mul_of_nonneg_left h1 he0
      have h3 : 4 * e ≤ 1 - e := by linarith
      have h4 : (4 * e) * r₀ ≤ (1 - e) * r₀ := mul_le_mul_of_nonneg_right h3 h0.le
      linarith
    have he_le2 : e * (1 - r₁) ≤ (1 - e) * (1 - r₀) := by
      have h0 : 0 < 1 - r₀ := by linarith
      have h1 : 1 - r₁ ≤ 4 * (1 - r₀) := (div_le_iff₀ h0).mp hrat1
      have h2 : e * (1 - r₁) ≤ e * (4 * (1 - r₀)) := mul_le_mul_of_nonneg_left h1 he0
      have h3 : 4 * e ≤ 1 - e := by linarith
      have h4 : (4 * e) * (1 - r₀) ≤ (1 - e) * (1 - r₀) := mul_le_mul_of_nonneg_right h3 h0.le
      linarith
    rw [min_eq_left he_le1, min_eq_left he_le2]
    ring
  · intro Ω _ dist e_err he q s D_pi hq0 hq_ub hs hKL_avg hD_lo hDpi
    have hpt : ∀ ω : Ω,
        (if 1 / 5 < e_err ω then dist.prob ω * (2 * (1 / 5 - q) ^ 2) else 0) ≤
          dist.prob ω * binKL (e_err ω) q := by
      intro ω
      have hkl_nn := binKL_ge_two_sq_of_mem_Icc (he ω).1 (he ω).2 hq0 (by linarith)
      split_ifs with hgt
      · have hdiff : 1 / 5 - q ≤ e_err ω - q := by linarith
        have hsq : (1 / 5 - q) ^ 2 ≤ (e_err ω - q) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hdiff 2
        exact mul_le_mul_of_nonneg_left (by linarith) (dist.nonneg ω)
      · exact mul_nonneg (dist.nonneg ω) (le_trans (by positivity) hkl_nn)
    have hs_pin := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hpt ω)
    have hlhs : ∑ ω : Ω, (if 1 / 5 < e_err ω then dist.prob ω * (2 * (1 / 5 - q) ^ 2) else 0) =
        (∑ ω : Ω with 1 / 5 < e_err ω, dist.prob ω) * (2 * (1 / 5 - q) ^ 2) := by
      rw [← Finset.sum_filter, Finset.sum_mul]
    rw [hlhs] at hs_pin
    have hmass_nn : 0 ≤ ∑ ω : Ω with 1 / 5 < e_err ω, dist.prob ω :=
      Finset.sum_nonneg (fun _ _ => dist.nonneg _)
    have hcoef_lo : (1 / 30 : ℝ) ≤ 2 * (1 / 5 - q) ^ 2 := by nlinarith
    have h15 : (1 / 2 : ℝ) * (∑ ω : Ω with 1 / 5 < e_err ω, dist.prob ω) ≤ 15 * s := by
      have h1 : (1 / 30 : ℝ) * (∑ ω : Ω with 1 / 5 < e_err ω, dist.prob ω) ≤ s := by
        nlinarith [mul_le_mul_of_nonneg_right hcoef_lo hmass_nn]
      linarith
    exact ⟨h15, by linarith⟩
  · intro ΩP _ distP D_of q e_star h s hgap _hs hD_lo hD_avg
    set T : ΩP → ℝ := fun π => D_of π - (q - 16 * s)
    have hT_nn : ∀ π, 0 ≤ T π := fun π => by dsimp [T]; linarith [hD_lo π]
    have hT_avg : ∑ π, distP.prob π * T π ≤ h + 16 * s := by
      have h1 : ∑ π : ΩP, distP.prob π * T π = (∑ π, distP.prob π * D_of π) - (q - 16 * s) := by
        dsimp [T]
        have hpt : ∀ π : ΩP, distP.prob π * (D_of π - (q - 16 * s)) =
            distP.prob π * D_of π - (q - 16 * s) * distP.prob π := fun π => by ring
        simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, distP.sum_one, mul_one]
      linarith
    have hpt : ∀ π : ΩP,
        (if e_star - 0.01 < D_of π then distP.prob π * (1 / 40 : ℝ) else 0) ≤
          distP.prob π * T π := by
      intro π
      split_ifs with hgt
      · have hT_gt : (1 / 40 : ℝ) ≤ T π := by dsimp [T]; linarith
        exact mul_le_mul_of_nonneg_left hT_gt (distP.nonneg π)
      · exact mul_nonneg (distP.nonneg π) (hT_nn π)
    have hs_mk := Finset.sum_le_sum (fun π (_ : π ∈ Finset.univ) => hpt π)
    have hlhs : ∑ π : ΩP, (if e_star - 0.01 < D_of π then distP.prob π * (1 / 40 : ℝ) else 0) =
        (∑ π : ΩP with e_star - 0.01 < D_of π, distP.prob π) * (1 / 40 : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_mul]
    linarith

/-- **ZR4**: Matching converse and conditional-release construction across `[0, h]`:
converse reduces `.007 E[1_{good} R_{L-j}] ≤ 9 g_+ / β^2 + C s / β^2` and absorbs `T_{40 h}`
via `ZR2a` into `B_h`; construction splits `(1 - h)` low-variance pilot branches and `h`
fair-guess branches so `D_dec ≤ (1 - h) q + h / 2 ≤ q + h` and `barDelta ≤ T_h(L - j) + Δ(L)`. -/
theorem zr4_matching_converse_construction :
    (∀ (Δ_L T_40h T_h B_h g_plus s β : ℝ) (k : ℕ) (C_abs : ℝ),
      0 < β → β ≤ 3 / 5 → 1 ≤ k → k ≤ 2 → 0 ≤ s → 0 ≤ g_plus → 0 ≤ Δ_L → 0 ≤ T_40h →
      0 ≤ T_h → 0 < C_abs →
      (k = 1 → g_plus ≤ 20 * s) →
      (k = 2 → g_plus ≤ 20 * β * Real.sqrt s + 40 * s) →
      s < 0.00001 * β ^ 2 →
      (0.997 : ℝ) * Δ_L ≤ 9 * g_plus / β ^ 2 + 100 * s / β ^ 2 →
      (0.007 : ℝ) * (T_40h - 640 * s) ≤ 9 * g_plus / β ^ 2 + 100 * s / β ^ 2 →
      T_h ≤ C_abs * (Δ_L + T_40h) →
      B_h ≤ C_abs * (s + (Δ_L + T_h) ^ k * β ^ 2) →
      ∃ C_conv : ℝ, 0 < C_conv ∧
        B_h ≤ C_conv * s) ∧
    (∀ (q h T_h Δ_L : ℝ),
      0 ≤ q → q ≤ 1 / 2 → 0 ≤ h → h ≤ 1 → 0 ≤ T_h → 0 ≤ Δ_L →
      (1 - h) * q + h / 2 ≤ q + h ∧
      T_h + Δ_L ≤ (Δ_L + T_h)) := by
  refine ⟨?_, ?_⟩
  · intro Δ_L T_40h T_h B_h g_plus s β k C_abs hβ0 hβ_ub hk1 hk2 hs_nn _hg_nn hΔL _hT40 hTh hC_abs
      hg1 hg2 hs_small hΔ_bd hT40_bd hTh_abs hBh_ub
    have hk12 : k = 1 ∨ k = 2 := by omega
    have hβ_le1 : β ^ 2 ≤ 1 := by nlinarith
    have hs_div_nn : 0 ≤ s / β ^ 2 := div_nonneg hs_nn (sq_nonneg β)
    have h640_s : 640 * s ≤ 640 * (s / β ^ 2) := by
      have h1 : 640 * s * β ^ 2 ≤ 640 * s := mul_le_of_le_one_right (by linarith) hβ_le1
      rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hβ0)]
      exact h1
    have hsum_k : ∃ M : ℝ, 0 < M ∧ (Δ_L + T_h) ^ k * β ^ 2 ≤ M * s := by
      have hs_le_sr : s ≤ 0.004 * β * Real.sqrt s := by
        have h1 : s ≤ (0.004 * β) ^ 2 := by nlinarith [sq_pos_of_pos hβ0]
        have h2 := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_sq (by linarith)] at h2
        have h3 : s = Real.sqrt s * Real.sqrt s := (Real.mul_self_sqrt hs_nn).symm
        nlinarith [Real.sqrt_nonneg s]
      rcases hk12 with rfl | rfl
      · have hg := hg1 rfl
        have h9g : 9 * g_plus / β ^ 2 + 100 * s / β ^ 2 ≤ 280 * s / β ^ 2 := by
          have h1 : 9 * g_plus + 100 * s ≤ 280 * s := by linarith
          rw [← add_div]
          exact div_le_div_of_nonneg_right h1 (sq_nonneg β)
        have hΔ_s : Δ_L ≤ 300 * s / β ^ 2 := by
          have h1 : (0.997 : ℝ) * Δ_L ≤ 280 * s / β ^ 2 := by linarith
          have h2 : 280 * (s / β ^ 2) ≤ 0.997 * (300 * (s / β ^ 2)) := by linarith
          have hid1 : 280 * s / β ^ 2 = 280 * (s / β ^ 2) := by ring
          have hid2 : 300 * s / β ^ 2 = 300 * (s / β ^ 2) := by ring
          linarith
        have hT40_s : T_40h ≤ 50000 * s / β ^ 2 := by
          have h1 : 0.007 * T_40h ≤ 280 * s / β ^ 2 + 0.007 * 640 * s := by linarith
          have h2 : 280 * s / β ^ 2 + 0.007 * 640 * s ≤ 300 * (s / β ^ 2) := by
            have hid : 280 * s / β ^ 2 = 280 * (s / β ^ 2) := by ring
            linarith
          have h3 : 300 * (s / β ^ 2) ≤ 0.007 * (50000 * (s / β ^ 2)) := by linarith
          have hid2 : 50000 * s / β ^ 2 = 50000 * (s / β ^ 2) := by ring
          linarith
        have hTh_s : T_h ≤ C_abs * (50300 * s / β ^ 2) := by
          have h1 : Δ_L + T_40h ≤ 50300 * s / β ^ 2 := by
            have hid : 300 * s / β ^ 2 + 50000 * s / β ^ 2 = 50300 * s / β ^ 2 := by ring
            linarith
          exact le_trans hTh_abs (mul_le_mul_of_nonneg_left h1 hC_abs.le)
        have hcomb : (Δ_L + T_h) ^ 1 * β ^ 2 ≤ (300 + C_abs * 50300) * s := by
          rw [pow_one]
          have h1 : Δ_L + T_h ≤ (300 + C_abs * 50300) * s / β ^ 2 := by
            have hid : 300 * s / β ^ 2 + C_abs * (50300 * s / β ^ 2) =
                (300 + C_abs * 50300) * s / β ^ 2 := by ring
            linarith
          have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg β)
          have hcan : ((300 + C_abs * 50300) * s / β ^ 2) * β ^ 2 = (300 + C_abs * 50300) * s :=
            div_mul_cancel₀ _ (sq_pos_of_pos hβ0).ne'
          linarith
        exact ⟨300 + C_abs * 50300, by positivity, hcomb⟩
      · have hg := hg2 rfl
        have hs_b_sr : s ≤ 0.004 * β * Real.sqrt s := hs_le_sr
        have hnum_sr : 9 * g_plus + 100 * s ≤ 182 * β * Real.sqrt s := by linarith
        have h9g : 9 * g_plus / β ^ 2 + 100 * s / β ^ 2 ≤ 182 * β * Real.sqrt s / β ^ 2 := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right hnum_sr (sq_nonneg β)
        have hsr_nn : 0 ≤ β * Real.sqrt s / β ^ 2 := div_nonneg (mul_nonneg hβ0.le (Real.sqrt_nonneg _)) (sq_nonneg β)
        have hΔ_s : Δ_L ≤ 200 * β * Real.sqrt s / β ^ 2 := by
          have h1 : (0.997 : ℝ) * Δ_L ≤ 182 * (β * Real.sqrt s / β ^ 2) := by
            have hid : 182 * β * Real.sqrt s / β ^ 2 = 182 * (β * Real.sqrt s / β ^ 2) := by ring
            linarith
          have h2 : 182 * (β * Real.sqrt s / β ^ 2) ≤ 0.997 * (200 * (β * Real.sqrt s / β ^ 2)) := by
            linarith
          have hid2 : 200 * β * Real.sqrt s / β ^ 2 = 200 * (β * Real.sqrt s / β ^ 2) := by ring
          linarith
        have h640_sr : 640 * s ≤ 3 * (β * Real.sqrt s / β ^ 2) := by
          have h1 : 640 * s ≤ 3 * β * Real.sqrt s := by linarith
          have h2 : 3 * β * Real.sqrt s ≤ 3 * (β * Real.sqrt s / β ^ 2) := by
            have h3 : 0 ≤ 3 * β * Real.sqrt s := mul_nonneg (mul_nonneg (by norm_num) hβ0.le) (Real.sqrt_nonneg _)
            have h4 : (3 * β * Real.sqrt s) * β ^ 2 ≤ 3 * β * Real.sqrt s := mul_le_of_le_one_right h3 hβ_le1
            have hid : 3 * (β * Real.sqrt s / β ^ 2) = (3 * β * Real.sqrt s) / β ^ 2 := by ring
            rw [hid, le_div_iff₀ (sq_pos_of_pos hβ0)]
            exact h4
          linarith
        have hT40_s : T_40h ≤ 30000 * β * Real.sqrt s / β ^ 2 := by
          have h1 : 0.007 * T_40h ≤ 182 * (β * Real.sqrt s / β ^ 2) + 0.007 * 3 * (β * Real.sqrt s / β ^ 2) := by
            have hid : 182 * β * Real.sqrt s / β ^ 2 = 182 * (β * Real.sqrt s / β ^ 2) := by ring
            linarith
          have h2 : 182 * (β * Real.sqrt s / β ^ 2) + 0.007 * 3 * (β * Real.sqrt s / β ^ 2) ≤
              0.007 * (30000 * (β * Real.sqrt s / β ^ 2)) := by linarith
          have hid2 : 30000 * β * Real.sqrt s / β ^ 2 = 30000 * (β * Real.sqrt s / β ^ 2) := by ring
          linarith
        have hTh_s : T_h ≤ C_abs * (30200 * β * Real.sqrt s / β ^ 2) := by
          have h1 : Δ_L + T_40h ≤ 30200 * β * Real.sqrt s / β ^ 2 := by
            have hid : 200 * β * Real.sqrt s / β ^ 2 + 30000 * β * Real.sqrt s / β ^ 2 =
                30200 * β * Real.sqrt s / β ^ 2 := by ring
            linarith
          exact le_trans hTh_abs (mul_le_mul_of_nonneg_left h1 hC_abs.le)
        set K_coef : ℝ := 200 + C_abs * 30200
        have hK_pos : 0 < K_coef := by positivity
        have hsum_bd : β ^ 2 * (Δ_L + T_h) ≤ K_coef * β * Real.sqrt s := by
          have h1 : Δ_L + T_h ≤ K_coef * β * Real.sqrt s / β ^ 2 := by
            have hid : 200 * β * Real.sqrt s / β ^ 2 + C_abs * (30200 * β * Real.sqrt s / β ^ 2) =
                K_coef * β * Real.sqrt s / β ^ 2 := by dsimp [K_coef]; ring
            linarith
          have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg β)
          have hcan : β ^ 2 * (K_coef * β * Real.sqrt s / β ^ 2) = K_coef * β * Real.sqrt s := by
            field_simp [(sq_pos_of_pos hβ0).ne']
          linarith
        have hsq : (β ^ 2 * (Δ_L + T_h)) ^ 2 ≤ (K_coef * β * Real.sqrt s) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (sq_nonneg β) (add_nonneg hΔL hTh)) hsum_bd 2
        rw [mul_pow, mul_pow, Real.sq_sqrt hs_nn] at hsq
        have hle_s : (Δ_L + T_h) ^ 2 * β ^ 2 ≤ K_coef ^ 2 * s := by
          apply le_of_mul_le_mul_left _ (sq_pos_of_pos hβ0)
          have hid1 : β ^ 2 * ((Δ_L + T_h) ^ 2 * β ^ 2) = (β ^ 2) ^ 2 * (Δ_L + T_h) ^ 2 := by ring
          have hid2 : β ^ 2 * (K_coef ^ 2 * s) = K_coef ^ 2 * β ^ 2 * s := by ring
          linarith
        exact ⟨K_coef ^ 2, sq_pos_of_pos hK_pos, hle_s⟩
    obtain ⟨M, hM_pos, hM_bd⟩ := hsum_k
    refine ⟨C_abs * (1 + M), by positivity, ?_⟩
    have h1 : s + (Δ_L + T_h) ^ k * β ^ 2 ≤ (1 + M) * s := by linarith
    have h2 : C_abs * (s + (Δ_L + T_h) ^ k * β ^ 2) ≤ C_abs * ((1 + M) * s) :=
      mul_le_mul_of_nonneg_left h1 hC_abs.le
    linarith
  · intro q h T_h Δ_L _hq0 hq1 hh0 _hh1 _hT _hΔ
    refine ⟨?_, le_of_eq (add_comm T_h Δ_L)⟩
    nlinarith

/-- Integer all-reserve scheduling functional
`B_h = min_{0 ≤ j ≤ L} { f_n(j) + δ * (Δ(L) + T_h(L - j))^k }`. -/
noncomputable def zrReserveB (L n k : ℕ) (δ Δ_L : ℝ) (T_h : ℕ → ℝ) : ℝ :=
  ((Finset.range (L + 1)).image (fun j => qcLogDepthPenalty n j + δ * (Δ_L + T_h (L - j)) ^ k)).min'
    (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩)

/-- **ZR1**: All-deployment-reserve law across `0 ≤ h < 1/20` and `k ∈ {1, 2}`:
`r*_int - r_pair(p, q) - R_ref ≍ ϑ + f_n(K) + (a_K^2 - z^2)_+ + C_k + min{δ, B_h}`,
with `h = 0` recovering the ordered law (`T_0(P) = Δ(P)`) and fixed `h ≥ h_0 > 0` simplifying
to `f_n(L) + δ Δ(L)^k`. -/
theorem zr1_all_deployment_reserve_law :
    (∀ (L n k : ℕ) (δ : ℝ) (Δ : ℕ → ℝ),
      1 ≤ n → 0 ≤ δ → (∀ P, 0 ≤ Δ P) → (∀ ⦃P₁ P₂ : ℕ⦄, P₁ ≤ P₂ → Δ P₂ ≤ Δ P₁) →
      zrReserveB L n k δ (Δ L) Δ ≤ 2 ^ k *
        ((Finset.range (L + 1)).image (fun j => qcLogDepthPenalty n j + δ * (Δ (L - j)) ^ k)).min'
          (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩)) ∧
    (∀ (L n k : ℕ) (δ Δ_L C_h0 : ℝ) (T_h : ℕ → ℝ),
      4 ≤ L → 1 ≤ n → 0 ≤ δ → 0 ≤ Δ_L → (∀ P, 0 ≤ T_h P) → 1 ≤ C_h0 →
      T_h (L - L / 4) ≤ C_h0 * Δ_L →
      zrReserveB L n k δ Δ_L T_h ≤ 7 * qcLogDepthPenalty n L + (1 + C_h0) ^ k * (δ * Δ_L ^ k)) ∧
    (∀ (K H d k : ℕ) (ϑ f_n_K f_n_L Δ_L T_40h T_h B_h z a_K C_k δ g_plus s β C_abs C_ck : ℝ),
      1 ≤ k → k ≤ 2 → 0 < β → β ≤ 3 / 5 → 0 < δ → δ ≤ β ^ 2 → 0 < C_abs → 0 < C_ck →
      0 ≤ ϑ → 0 ≤ f_n_K → 0 ≤ f_n_L → f_n_K ≤ f_n_L →
      0 ≤ Δ_L → 0 ≤ T_40h → 0 ≤ T_h → 0 ≤ B_h → 0 ≤ z → 0 ≤ a_K → 0 ≤ C_k → 0 ≤ g_plus → 0 ≤ s →
      (1 / 2 : ℝ) * ϑ ≤ s →
      (0.00001 * β ^ 2 ≤ s → (1 / 4 : ℝ) * f_n_K ≤ s) →
      (s < 0.00001 * β ^ 2 → d ≤ K ∧ d ≤ H ∧ (1 / 4 : ℝ) * f_n_L ≤ s) →
      (1 / 2 : ℝ) * max 0 (a_K ^ 2 - z ^ 2) ≤ s →
      C_k ≤ C_ck * s →
      (k = 1 → g_plus ≤ 20 * s) →
      (k = 2 → g_plus ≤ 20 * β * Real.sqrt s + 40 * s) →
      (s < 0.00001 * β ^ 2 → (0.997 : ℝ) * Δ_L ≤ 9 * g_plus / β ^ 2 + 100 * s / β ^ 2) →
      (s < 0.00001 * β ^ 2 → (0.007 : ℝ) * (T_40h - 640 * s) ≤ 9 * g_plus / β ^ 2 + 100 * s / β ^ 2) →
      T_h ≤ C_abs * (Δ_L + T_40h) →
      B_h ≤ C_abs * (s + (Δ_L + T_h) ^ k * β ^ 2) →
      ∃ c_lo > 0,
        let B_val : ℝ := if d ≤ K ∧ d ≤ H then B_h else 1 + δ
        c_lo * (ϑ + f_n_K + max 0 (a_K ^ 2 - z ^ 2) + C_k + min δ B_val) ≤ s) ∧
    (∀ (K H d L n k j : ℕ) (ϑ f_n_K z a_K C_k δ q h Δ_L : ℝ) (T_h : ℕ → ℝ),
      1 ≤ n → j ≤ L → 0 ≤ ϑ → 0 ≤ f_n_K → 0 ≤ z → 0 ≤ a_K → 0 ≤ C_k → 0 ≤ δ →
      0 ≤ q → q ≤ 1 / 2 → 0 ≤ h → h ≤ 1 → 0 ≤ Δ_L → (∀ P, 0 ≤ T_h P) →
      let B_h : ℝ := zrReserveB L n k δ Δ_L T_h
      let B_val : ℝ := if d ≤ K ∧ d ≤ H then B_h else 1 + δ
      let s_ach : ℝ := ϑ + f_n_K + max 0 (a_K ^ 2 - z ^ 2) + C_k + min δ B_val
      (1 - h) * q + h / 2 ≤ q + h ∧
      0 ≤ s_ach ∧
      s_ach ≤ ϑ + f_n_K + max 0 (a_K ^ 2 - z ^ 2) + C_k +
        min δ (if d ≤ K ∧ d ≤ H then qcLogDepthPenalty n j + δ * (Δ_L + T_h (L - j)) ^ k else 1 + δ) ∧
      (¬(d ≤ K ∧ d ≤ H) →
        s_ach = ϑ + f_n_K + max 0 (a_K ^ 2 - z ^ 2) + C_k + δ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L n k δ Δ hn1 hδ hΔ_nn hΔ_anti
    set S_ord := ((Finset.range (L + 1)).image (fun j => qcLogDepthPenalty n j + δ * (Δ (L - j)) ^ k))
    have hne : S_ord.Nonempty := Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    obtain ⟨j, hj_range, hj_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S_ord hne)
    have hB_le : zrReserveB L n k δ (Δ L) Δ ≤ qcLogDepthPenalty n j + δ * (Δ L + Δ (L - j)) ^ k := by
      unfold zrReserveB
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj_range)
    have hΔ_mono : Δ L ≤ Δ (L - j) := hΔ_anti (Nat.sub_le L j)
    have hpow_le : (Δ L + Δ (L - j)) ^ k ≤ (2 * Δ (L - j)) ^ k :=
      pow_le_pow_left₀ (add_nonneg (hΔ_nn _) (hΔ_nn _)) (by linarith) k
    rw [mul_pow] at hpow_le
    have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hpen_nn : 0 ≤ qcLogDepthPenalty n j := by
      unfold qcLogDepthPenalty
      set l : ℕ := min n (max 1 j)
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast le_min hn1 (le_max_left 1 j)
      exact div_nonneg (by linarith [Real.log_nonneg hl1]) (by linarith)
    have h1 : qcLogDepthPenalty n j + δ * (Δ L + Δ (L - j)) ^ k ≤
        2 ^ k * (qcLogDepthPenalty n j + δ * (Δ (L - j)) ^ k) := by
      have hterm1 : qcLogDepthPenalty n j ≤ 2 ^ k * qcLogDepthPenalty n j :=
        le_mul_of_one_le_left hpen_nn h2k_ge1
      have hterm2 : δ * (Δ L + Δ (L - j)) ^ k ≤ 2 ^ k * (δ * (Δ (L - j)) ^ k) := by
        have hm := mul_le_mul_of_nonneg_left hpow_le hδ
        linarith
      linarith
    rw [← hj_eq]
    exact le_trans hB_le h1
  · intro L n k δ Δ_L C_h0 T_h hL4 hn1 hδ hΔL _hTh hCh0 hT_bound
    have hj_le : L / 4 ≤ L := Nat.div_le_self L 4
    have hB_le : zrReserveB L n k δ Δ_L T_h ≤ qcLogDepthPenalty n (L / 4) + δ * (Δ_L + T_h (L - L / 4)) ^ k := by
      unfold zrReserveB
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le)))
    have hpen_le : qcLogDepthPenalty n (L / 4) ≤ 7 * qcLogDepthPenalty n L := by
      unfold qcLogDepthPenalty
      set l1 : ℕ := min n (max 1 (L / 4))
      set l2 : ℕ := min n (max 1 L)
      have hl1_pos : (0 : ℝ) < (l1 : ℝ) := by
        have : 1 ≤ l1 := le_min hn1 (le_max_left 1 _); exact_mod_cast this
      have hl2_pos : (0 : ℝ) < (l2 : ℝ) := by
        have : 1 ≤ l2 := le_min hn1 (le_max_left 1 _); exact_mod_cast this
      have hl12 : l1 ≤ l2 :=
        le_min (min_le_left _ _) (le_trans (min_le_right _ _) (max_le (le_max_left _ _) (le_trans hj_le (le_max_right _ _))))
      have hlog_le : Real.log (l1 : ℝ) ≤ Real.log (l2 : ℝ) :=
        Real.log_le_log hl1_pos (by exact_mod_cast hl12)
      have h7l1 : l2 ≤ 7 * l1 := by
        dsimp [l1, l2]
        have hmod : L = 4 * (L / 4) + L % 4 := (Nat.div_add_mod L 4).symm
        have hmod_lt : L % 4 < 4 := Nat.mod_lt L (by norm_num)
        have hq_ge1 : 1 ≤ L / 4 := by omega
        have hL7 : L ≤ 7 * (L / 4) := by omega
        by_cases hnj : n ≤ max 1 L
        · by_cases hnj2 : n ≤ max 1 (L / 4) <;> omega
        · omega
      have h7l1_real : (l2 : ℝ) ≤ 7 * (l1 : ℝ) := by exact_mod_cast h7l1
      rw [div_le_iff₀ hl1_pos]
      have hrhs_eq : 7 * ((1 + Real.log (l2 : ℝ)) / (l2 : ℝ)) * (l1 : ℝ) =
          (1 + Real.log (l2 : ℝ)) * (7 * (l1 : ℝ) / (l2 : ℝ)) := by ring
      rw [hrhs_eq]
      have hratio : 1 ≤ 7 * (l1 : ℝ) / (l2 : ℝ) := by rwa [one_le_div hl2_pos]
      have hlog2_nn : 0 ≤ 1 + Real.log (l2 : ℝ) := by
        have hl2_1 : (1 : ℝ) ≤ (l2 : ℝ) := by exact_mod_cast le_min hn1 (le_max_left 1 L)
        linarith [Real.log_nonneg hl2_1]
      exact le_trans (by linarith) (le_mul_of_one_le_right hlog2_nn hratio)
    have hpow_le : (Δ_L + T_h (L - L / 4)) ^ k ≤ ((1 + C_h0) * Δ_L) ^ k := by
      have hsum : Δ_L + T_h (L - L / 4) ≤ (1 + C_h0) * Δ_L := by linarith
      exact pow_le_pow_left₀ (add_nonneg hΔL (_hTh _)) hsum k
    rw [mul_pow] at hpow_le
    have h2 : δ * (Δ_L + T_h (L - L / 4)) ^ k ≤ (1 + C_h0) ^ k * (δ * Δ_L ^ k) := by
      have hm := mul_le_mul_of_nonneg_left hpow_le hδ
      linarith
    linarith
  · intro K H d k ϑ f_n_K f_n_L Δ_L T_40h T_h B_h z a_K C_k δ g_plus s β C_abs C_ck
      hk1 hk2 hβ0 hβ_ub _hδ hδ_β hC_abs hC_ck hϑ _hfnK _hfnL hfn_mono hΔ_L hT40 hTh _hBh _hz _haK _hCk
      hg_nn hs_nn hθ hfn_big hfn_small hak_le hCk_le hg1 hg2 hΔ_bd hT40_bd hTh_abs hBh_ub
    by_cases hbig : 0.00001 * β ^ 2 ≤ s
    · have hfnK_le : f_n_K ≤ 4 * s := by linarith only [hfn_big hbig]
      have hδ_le : δ ≤ 100000 * s := by linarith only [hδ_β, hbig]
      set B_val : ℝ := if d ≤ K ∧ d ≤ H then B_h else 1 + δ
      have hmin_le : min δ B_val ≤ 100000 * s := le_trans (min_le_left _ _) hδ_le
      refine ⟨1 / (8 + C_ck + 100000), by positivity, ?_⟩
      dsimp only
      have hsum_le : ϑ + f_n_K + max 0 (a_K ^ 2 - z ^ 2) + C_k + min δ B_val ≤
          (8 + C_ck + 100000) * s := by
        linarith only [hθ, hfnK_le, hak_le, hCk_le, hmin_le]
      have hden_pos : 0 < 8 + C_ck + 100000 := by positivity
      rw [one_div, inv_mul_le_iff₀ hden_pos]
      exact hsum_le
    · have hsmall : s < 0.00001 * β ^ 2 := lt_of_not_ge hbig
      have hsub := hfn_small hsmall
      have hcond : d ≤ K ∧ d ≤ H := ⟨hsub.1, hsub.2.1⟩
      have hfnK_le : f_n_K ≤ 4 * s := by linarith only [hfn_mono, hsub.2.2]
      obtain ⟨C_conv, hC_conv, hBh_le⟩ :=
        zr4_matching_converse_construction.1 Δ_L T_40h T_h B_h g_plus s β k C_abs
          hβ0 hβ_ub hk1 hk2 hs_nn hg_nn hΔ_L hT40 hTh hC_abs hg1 hg2 hsmall
          (hΔ_bd hsmall) (hT40_bd hsmall) hTh_abs hBh_ub
      set B_val : ℝ := if d ≤ K ∧ d ≤ H then B_h else 1 + δ
      have hBval_eq : B_val = B_h := by
        dsimp [B_val]
        split_ifs
        rfl
      have hmin_le : min δ B_val ≤ C_conv * s := by
        rw [hBval_eq]
        exact le_trans (min_le_right _ _) hBh_le
      refine ⟨1 / (8 + C_ck + C_conv), by positivity, ?_⟩
      dsimp only
      have hsum_le : ϑ + f_n_K + max 0 (a_K ^ 2 - z ^ 2) + C_k + min δ B_val ≤
          (8 + C_ck + C_conv) * s := by
        linarith only [hθ, hfnK_le, hak_le, hCk_le, hmin_le]
      have hden_pos : 0 < 8 + C_ck + C_conv := by positivity
      rw [one_div, inv_mul_le_iff₀ hden_pos]
      exact hsum_le
  · intro K H d L n k j ϑ f_n_K z a_K C_k δ q h Δ_L T_h hn1 hjL hϑ hfnK _hz _haK hCk hδ
      hq0 hq1 hh0 hh1 hΔ_L hTh B_h B_val s_ach
    have hD_mix : (1 - h) * q + h / 2 ≤ q + h :=
      (zr4_matching_converse_construction.2 q h (T_h (L - j)) Δ_L hq0 hq1 hh0 hh1 (hTh _) hΔ_L).1
    have hBh_nn : 0 ≤ B_h := by
      dsimp [B_h, zrReserveB]
      set S_res := (Finset.range (L + 1)).image (fun i => qcLogDepthPenalty n i + δ * (Δ_L + T_h (L - i)) ^ k)
      have hne : S_res.Nonempty := Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      obtain ⟨i, _hi_range, hi_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S_res hne)
      rw [← hi_eq]
      have hpen_nn : 0 ≤ qcLogDepthPenalty n i := by
        unfold qcLogDepthPenalty
        set li : ℕ := min n (max 1 i)
        have hli : (1 : ℝ) ≤ (li : ℝ) := by exact_mod_cast le_min hn1 (le_max_left 1 i)
        exact div_nonneg (by linarith only [Real.log_nonneg hli]) (by linarith only [hli])
      have hpow_nn : 0 ≤ δ * (Δ_L + T_h (L - i)) ^ k :=
        mul_nonneg hδ (pow_nonneg (add_nonneg hΔ_L (hTh _)) _)
      exact add_nonneg hpen_nn hpow_nn
    have hBval_nn : 0 ≤ B_val := by
      dsimp [B_val]
      split_ifs
      · exact hBh_nn
      · linarith only [hδ]
    have hs_nn : 0 ≤ s_ach := by
      dsimp [s_ach]
      exact add_nonneg (add_nonneg (add_nonneg (add_nonneg hϑ hfnK) (le_max_left _ _)) hCk)
        (le_min hδ hBval_nn)
    have hBh_ub : B_h ≤ qcLogDepthPenalty n j + δ * (Δ_L + T_h (L - j)) ^ k := by
      dsimp [B_h, zrReserveB]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hjL)))
    have hach_le : s_ach ≤ ϑ + f_n_K + max 0 (a_K ^ 2 - z ^ 2) + C_k +
        min δ (if d ≤ K ∧ d ≤ H then qcLogDepthPenalty n j + δ * (Δ_L + T_h (L - j)) ^ k else 1 + δ) := by
      dsimp [s_ach, B_val]
      split_ifs
      · linarith only [min_le_min_left δ hBh_ub]
      · exact le_rfl
    have hach_out : ¬(d ≤ K ∧ d ≤ H) →
        s_ach = ϑ + f_n_K + max 0 (a_K ^ 2 - z ^ 2) + C_k + δ := by
      intro hno
      dsimp [s_ach, B_val]
      split_ifs
      rw [min_eq_left (by linarith only [hδ] : δ ≤ 1 + δ)]
    exact ⟨hD_mix, hs_nn, hach_le, hach_out⟩

/-- Binary crossover denominator rate
`R_bin(L, k, h) = (ln L)^2 / (L * (ln ln L + max 0 ((ln L) / k - ln(1 / h))))`. -/
noncomputable def zrBinaryCrossoverRate (L k : ℕ) (h : ℝ) : ℝ :=
  (Real.log (L : ℝ)) ^ 2 /
    ((L : ℝ) * (Real.log (Real.log (L : ℝ)) +
      max 0 (Real.log (L : ℝ) / (k : ℝ) - (if h = 0 then 0 else Real.log (1 / h)))))

/-- **ZR5**: Exact binary crossover at `α = 1 / k` (`h = L^{-α}`):
`(1)` proxy inequalities `Y(a, z)^2 ≥ a^2` and `Y(a, z)^2 ≥ 2 a^2 - z^2` for all `a, z ≥ 0`;
`(2)` `zrBinaryCrossoverRate L k (L^{-α}) ≍ (ln L) / L` for `0 < α < 1 / k`;
`(3)` `zrBinaryCrossoverRate L k (L^{-α}) = (ln L)^2 / (L ln ln L)` for `α ≥ 1 / k` or `h = 0`. -/
theorem zr5_binary_reserve_crossover_at_inv_k :
    (∀ a z : ℝ, 0 ≤ a → 0 ≤ z →
      a ^ 2 ≤ zrY a z ^ 2 ∧ 2 * a ^ 2 - z ^ 2 ≤ zrY a z ^ 2) ∧
    (∀ (L k : ℕ) (α : ℝ),
      2048 ≤ L → 1 ≤ k → 0 < α → α < 1 / (k : ℝ) →
      let h : ℝ := Real.exp (-α * Real.log (L : ℝ))
      let r_bin : ℝ := zrBinaryCrossoverRate L k h
      let order_free : ℝ := Real.log (L : ℝ) / (L : ℝ)
      (1 / (1 + (1 / (k : ℝ) - α))) * order_free ≤ r_bin ∧
      r_bin ≤ (1 / (1 / (k : ℝ) - α)) * order_free) ∧
    (∀ (L k : ℕ) (α : ℝ),
      2048 ≤ L → 1 ≤ k → 1 / (k : ℝ) ≤ α →
      let h : ℝ := Real.exp (-α * Real.log (L : ℝ))
      zrBinaryCrossoverRate L k h =
        (Real.log (L : ℝ)) ^ 2 / ((L : ℝ) * Real.log (Real.log (L : ℝ)))) ∧
    (∀ {Ω : Type*} [Fintype Ω] (dist : FinDist Ω) (v : Ω → ℝ) (Q_ab a b' : ℝ),
      0 < a → 0 < b' → 0 ≤ Q_ab → 1 ≤ a * b' → (∀ ω, b' ≤ v ω) →
      let T_rb : ℝ := ∑ ω, dist.prob ω * (4 * Q_ab / (1 + Real.exp (-(4 * (a * v ω) ^ 2))))
      (16 / 17 : ℝ) * (4 * Q_ab) ≤ T_rb ∧ T_rb ≤ 4 * Q_ab) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a z ha _hz
    unfold zrY
    by_cases haz : a ≤ z
    · rw [max_eq_left (sub_nonpos.mpr haz), add_zero]
      exact ⟨le_rfl, by nlinarith [mul_nonneg (by linarith : 0 ≤ z + a) (by linarith : 0 ≤ z - a)]⟩
    · have hza : z < a := lt_of_not_ge haz
      rw [max_eq_right (sub_nonneg.mpr hza.le)]
      have h1 : (a + (a - z)) ^ 2 - a ^ 2 = (a - z) * (3 * a - z) := by ring
      have h2 : (a + (a - z)) ^ 2 - (2 * a ^ 2 - z ^ 2) = 2 * (a - z) ^ 2 := by ring
      have hp1 : 0 ≤ (a - z) * (3 * a - z) := mul_nonneg (by linarith) (by linarith)
      have hp2 : 0 ≤ 2 * (a - z) ^ 2 := by positivity
      exact ⟨by linarith, by linarith⟩
  · intro L k α hL _hk _hα0 hα_lt h r_bin order_free
    have hL_real : (2048 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
    have hlogL_gt : (7.6 : ℝ) < Real.log (L : ℝ) := by
      have h2048 : (2048 : ℝ) = 2 ^ 11 := by norm_num
      have hl : (7.6 : ℝ) < Real.log (2048 : ℝ) := by
        rw [h2048, Real.log_pow]; push_cast; linarith [log_two_gt_0693]
      exact lt_of_lt_of_le hl (Real.log_le_log (by norm_num) hL_real)
    have hlogL_pos : 0 < Real.log (L : ℝ) := by linarith
    have hll_pos : 0 < Real.log (Real.log (L : ℝ)) := by
      have h1 : (1 : ℝ) < Real.log (L : ℝ) := by linarith
      exact Real.log_pos h1
    have hll_le : Real.log (Real.log (L : ℝ)) ≤ Real.log (L : ℝ) :=
      (Real.log_le_sub_one_of_pos hlogL_pos).trans (by linarith)
    have hh_pos : 0 < h := Real.exp_pos _
    have hlog_inv : Real.log (1 / h) = α * Real.log (L : ℝ) := by
      dsimp [h]
      rw [one_div, Real.log_inv, Real.log_exp]
      ring
    have hmax_eq : max 0 (Real.log (L : ℝ) / (k : ℝ) - (if h = 0 then 0 else Real.log (1 / h))) =
        (1 / (k : ℝ) - α) * Real.log (L : ℝ) := by
      split_ifs with hh0
      · exfalso; exact hh_pos.ne' hh0
      · rw [hlog_inv]
        have heq : Real.log (L : ℝ) / (k : ℝ) - α * Real.log (L : ℝ) = (1 / (k : ℝ) - α) * Real.log (L : ℝ) := by
          ring
        rw [heq]
        exact max_eq_right (mul_nonneg (by linarith) hlogL_pos.le)
    have hden_lo : (1 / (k : ℝ) - α) * Real.log (L : ℝ) ≤
        Real.log (Real.log (L : ℝ)) + (1 / (k : ℝ) - α) * Real.log (L : ℝ) := by linarith
    have hden_hi : Real.log (Real.log (L : ℝ)) + (1 / (k : ℝ) - α) * Real.log (L : ℝ) ≤
        (1 + (1 / (k : ℝ) - α)) * Real.log (L : ℝ) := by linarith
    have hr_eq : r_bin = (Real.log (L : ℝ)) ^ 2 /
        ((L : ℝ) * (Real.log (Real.log (L : ℝ)) + (1 / (k : ℝ) - α) * Real.log (L : ℝ))) := by
      dsimp [r_bin, zrBinaryCrossoverRate]
      rw [hmax_eq]
    rw [hr_eq]
    have hlo_eq : (1 / (1 + (1 / (k : ℝ) - α))) * order_free =
        (Real.log (L : ℝ)) ^ 2 / ((L : ℝ) * ((1 + (1 / (k : ℝ) - α)) * Real.log (L : ℝ))) := by
      dsimp [order_free]
      field_simp [hL_pos.ne', hlogL_pos.ne', (by linarith : 1 + (1 / (k : ℝ) - α) ≠ 0)]
    have hhi_eq : (1 / (1 / (k : ℝ) - α)) * order_free =
        (Real.log (L : ℝ)) ^ 2 / ((L : ℝ) * ((1 / (k : ℝ) - α) * Real.log (L : ℝ))) := by
      dsimp [order_free]
      field_simp [hL_pos.ne', hlogL_pos.ne', (by linarith : 1 / (k : ℝ) - α ≠ 0)]
    rw [hlo_eq, hhi_eq]
    exact ⟨div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (mul_le_mul_of_nonneg_left hden_hi hL_pos.le),
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (mul_le_mul_of_nonneg_left hden_lo hL_pos.le)⟩
  · intro L k α hL _hk hα h
    have hL_real : (2048 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hlogL_pos : 0 < Real.log (L : ℝ) := by
      have h2048 : (2048 : ℝ) = 2 ^ 11 := by norm_num
      have hl : (7.6 : ℝ) < Real.log (2048 : ℝ) := by
        rw [h2048, Real.log_pow]; push_cast; linarith [log_two_gt_0693]
      linarith [Real.log_le_log (by norm_num) hL_real]
    have hh_pos : 0 < h := Real.exp_pos _
    have hlog_inv : Real.log (1 / h) = α * Real.log (L : ℝ) := by
      dsimp [h]; rw [one_div, Real.log_inv, Real.log_exp]; ring
    unfold zrBinaryCrossoverRate
    split_ifs with hh0
    · exfalso; exact hh_pos.ne' hh0
    · rw [hlog_inv]
      have hle0 : Real.log (L : ℝ) / (k : ℝ) - α * Real.log (L : ℝ) ≤ 0 := by
        have hid : Real.log (L : ℝ) / (k : ℝ) - α * Real.log (L : ℝ) = (1 / (k : ℝ) - α) * Real.log (L : ℝ) := by
          ring
        rw [hid]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hlogL_pos.le
      rw [max_eq_left hle0, add_zero]
  · intro Ω _ dist v Q_ab a _b' ha _hb hQ hab hv T_rb
    have hexp4 : (16 : ℝ) ≤ Real.exp 4 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have h2 : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith only [h1]
      have h4 : Real.exp 4 = (Real.exp 1 * Real.exp 1) * (Real.exp 1 * Real.exp 1) := by
        have harg : (4 : ℝ) = (1 + 1) + (1 + 1) := by norm_num
        rw [harg, Real.exp_add, Real.exp_add]
      nlinarith only [h2, h4]
    have hterm_bounds : ∀ ω : Ω,
        (16 / 17 : ℝ) * (4 * Q_ab) ≤ 4 * Q_ab / (1 + Real.exp (-(4 * (a * v ω) ^ 2))) ∧
        4 * Q_ab / (1 + Real.exp (-(4 * (a * v ω) ^ 2))) ≤ 4 * Q_ab := by
      intro ω
      have h1_le_av : 1 ≤ a * v ω := le_trans hab (mul_le_mul_of_nonneg_left (hv ω) ha.le)
      have h4_le_4av2 : 4 ≤ 4 * (a * v ω) ^ 2 := by nlinarith only [h1_le_av]
      have h_ge16 : 16 ≤ Real.exp (4 * (a * v ω) ^ 2) :=
        le_trans hexp4 (Real.exp_le_exp.mpr h4_le_4av2)
      have hexp_neg_le : Real.exp (-(4 * (a * v ω) ^ 2)) ≤ 1 / 16 := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16) h_ge16
      have hexp_neg_pos : 0 < Real.exp (-(4 * (a * v ω) ^ 2)) := Real.exp_pos _
      have hden_lo : (1 : ℝ) ≤ 1 + Real.exp (-(4 * (a * v ω) ^ 2)) := by linarith only [hexp_neg_pos]
      have hden_hi : 1 + Real.exp (-(4 * (a * v ω) ^ 2)) ≤ 17 / 16 := by linarith only [hexp_neg_le]
      have h4Q_nn : 0 ≤ 4 * Q_ab := by linarith only [hQ]
      refine ⟨?_, div_le_self h4Q_nn hden_lo⟩
      have hid : (16 / 17 : ℝ) * (4 * Q_ab) = (4 * Q_ab) / (17 / 16) := by ring
      rw [hid]
      exact div_le_div_of_nonneg_left h4Q_nn (by linarith only [hden_lo]) hden_hi
    have hs_lo : ∑ ω : Ω, dist.prob ω * ((16 / 17 : ℝ) * (4 * Q_ab)) ≤ T_rb :=
      Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hterm_bounds ω).1 (dist.nonneg ω))
    have hs_hi : T_rb ≤ ∑ ω : Ω, dist.prob ω * (4 * Q_ab) :=
      Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hterm_bounds ω).2 (dist.nonneg ω))
    rw [← Finset.sum_mul, dist.sum_one, one_mul] at hs_lo hs_hi
    exact ⟨hs_lo, hs_hi⟩

end AllDeploymentReserveTransition

end UMT1.Ch10

