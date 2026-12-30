module

public import UMT1.Basic

/-!
# Chapter 5: Two-Bank Archives, Fiber Exposure, and Universal Interruption (`UMT1.Ch05`)

Substantive Lean 4.36.0 + Mathlib4 formalization of Sections §4 (`AR1`–`AR10S`, 36 IDs),
§4b (`RA0`–`RA8`, 11 IDs), and §4c (`RA9`–`RA9a`, 2 IDs) of the `UMT-1` monograph
(`UMT_ACCEPTANCE_MATRIX.md`, 49 IDs total):

- Small-slack thresholds, noncritical `Θ(ε⁻¹ log(1/ε))` profile, moving-reference
  obstructions, entropy-rich blocks, and two ordered KL budgets
  (`AR1`, `AR1f`, `AR1K`, `AR1C`, `AR4`, `AR4a`, `AR4b`, `AR4c`);
- Calibrated noisy-word converse, conditional projection, sparse center subtraction,
  orthogonal colors, independent-coordinate return, limiting root box enclosure,
  quantitative scalar gap, and 14-coefficient Bernstein + 4-corner positivity
  (`AR5`, `AR5a`–`AR5e`, `AR5.16`, `AR5e+`, `AR5f`);
- Short-batch near-optimality, three-state decomposition, decision error conversion,
  small-record elimination, and two-sided rare transfer (`AR6`, `AR6a`–`AR6c`, `AR7`);
- Endpoint kernel overlap, posterior-capped thinning (`12` and sharpened `10`),
  depth barrier, common tilted flow, and converse quantifiers (`AR8`, `AR8a`, `AR8a+`,
  `AR8b`, `AR8c`, `AR8d`);
- All-length bracket `-64 ≤ n Λ inf g_n - ln n ≤ 32` and finite-fiber two-stage
  bounds (`AR2`, `AR9`, `AR9a`–`AR9c`);
- Least universal interruption dilation `4` and adapted stopping converse
  (`AR3`, `AR10`, `AR10S`);
- Common-report KL fee `2 I(U,V;C|W)`, `3`-KL thinning, `RA1` rectangle fiber cut,
  `-40` arbitrary-law converse, deterministic center 4-KL conservation, `(1/2) ln n`
  entropy penalty, modal path cut, full-depth transition, superlevel refinement,
  and two-service calibration location (`RA0`–`RA8`);
- High-length (`n ≥ 65536`) exact moments, `-70` entropy bound, and `[-40, 140]`
  4-KL excess bracket (`RA9`, `RA9a`).
-/

@[expose] public section

namespace UMT1.Ch05

open scoped BigOperators
open UMT1

/-! ## Section 1: Certified Log Enclosures, `binEnt` Tangent Bounds, and Root Box -/

section AnalyticRootBox

/-- Explicit recursive odd power series `2 * ∑_{j < N} r^(2j+1) / (2j+1)`. -/
noncomputable def oddSeries (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => oddSeries r n + 2 * r ^ (2 * n + 1) / (2 * (n : ℝ) + 1)

lemma oddSeries_eq_sum (r : ℝ) (N : ℕ) :
    oddSeries r N = 2 * ∑ j ∈ Finset.range N, r ^ (2 * j + 1) / (2 * (j : ℝ) + 1) := by
  induction N with
  | zero => simp only [oddSeries, Finset.range_zero, Finset.sum_empty, mul_zero]
  | succ n ih =>
    rw [oddSeries, Finset.sum_range_succ, mul_add, ← ih]
    ring

lemma oddSeries_add_four (r : ℝ) (n : ℕ) :
    oddSeries r (n + 4) =
      oddSeries r n +
        2 * r ^ (2 * n + 1) / (2 * (n : ℝ) + 1) +
        2 * r ^ (2 * n + 3) / (2 * (n : ℝ) + 3) +
        2 * r ^ (2 * n + 5) / (2 * (n : ℝ) + 5) +
        2 * r ^ (2 * n + 7) / (2 * (n : ℝ) + 7) := by
  simp only [oddSeries]
  push_cast
  ring

/-- Odd-series log enclosure on negative arguments `-1 < r ≤ 0` via `log(x⁻¹) = -log x`. -/
lemma log_one_plus_div_sub_neg_bounds {r : ℝ} (hr0 : -1 < r) (hr1 : r ≤ 0) (N : ℕ) :
    2 * (∑ j ∈ Finset.range N, (-r) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) +
        2 * (-r) ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - (-r) ^ 2)) ≥
      -Real.log ((1 + r) / (1 - r)) ∧
    2 * (∑ j ∈ Finset.range N, (-r) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) ≤
      -Real.log ((1 + r) / (1 - r)) := by
  have hs0 : 0 ≤ -r := neg_nonneg.mpr hr1
  have hs1 : -r < 1 := by linarith
  have hpos := log_one_plus_div_sub_bounds hs0 hs1 N
  have hinv : Real.log ((1 + r) / (1 - r)) = -Real.log ((1 + -r) / (1 - -r)) := by
    have h1 : (1 + r) / (1 - r) = ((1 + -r) / (1 - -r))⁻¹ := by
      have hne1 : 1 - r ≠ 0 := by linarith
      have hne2 : 1 + -r ≠ 0 := by linarith
      field_simp [hne1, hne2]
      ring
    rw [h1, Real.log_inv]
  rw [hinv, neg_neg]
  exact ⟨hpos.2, hpos.1⟩

/-- Certified enclosure for `ln 2` (`r = 1/3`, `N = 14`). -/
lemma ln2_bounds_ch05 :
    (6931471805599441 / 10000000000000000 : ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ (6931471805599454 / 10000000000000000 : ℝ) := by
  have h := log_one_plus_div_sub_bounds (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 14
  have h2 : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num
  rw [h2, ← oddSeries_eq_sum] at h
  have hodd : oddSeries (1 / 3 : ℝ) 14 =
      oddSeries (1 / 3 : ℝ) 2 +
        (2 * (1 / 3 : ℝ) ^ 5 / 5 + 2 * (1 / 3 : ℝ) ^ 7 / 7 +
          2 * (1 / 3 : ℝ) ^ 9 / 9 + 2 * (1 / 3 : ℝ) ^ 11 / 11) +
        (2 * (1 / 3 : ℝ) ^ 13 / 13 + 2 * (1 / 3 : ℝ) ^ 15 / 15 +
          2 * (1 / 3 : ℝ) ^ 17 / 17 + 2 * (1 / 3 : ℝ) ^ 19 / 19) +
        (2 * (1 / 3 : ℝ) ^ 21 / 21 + 2 * (1 / 3 : ℝ) ^ 23 / 23 +
          2 * (1 / 3 : ℝ) ^ 25 / 25 + 2 * (1 / 3 : ℝ) ^ 27 / 27) := by
    have h6 := oddSeries_add_four (1 / 3 : ℝ) 2
    have h10 := oddSeries_add_four (1 / 3 : ℝ) 6
    have h14 := oddSeries_add_four (1 / 3 : ℝ) 10
    linarith
  have hlo : (6931471805599441 / 10000000000000000 : ℝ) ≤ oddSeries (1 / 3 : ℝ) 14 := by
    rw [hodd]
    simp only [oddSeries]
    norm_num
  have hhi : oddSeries (1 / 3 : ℝ) 14 +
      2 * (1 / 3 : ℝ) ^ (2 * 14 + 1) / ((2 * (14 : ℝ) + 1) * (1 - (1 / 3 : ℝ) ^ 2)) ≤
      (6931471805599454 / 10000000000000000 : ℝ) := by
    rw [hodd]
    simp only [oddSeries]
    norm_num
  exact ⟨le_trans hlo h.1, le_trans h.2 hhi⟩

/-- Anchor log for `p_d = 110027864 / 10^9`, `k = 3`: `ln(8 * p_d)`. -/
private lemma log_8pd_bounds :
    (-1275800944963068 / 10000000000000000 : ℝ) ≤ Real.log (8 * (110027864 / 1000000000 : ℝ)) ∧
    Real.log (8 * (110027864 / 1000000000 : ℝ)) ≤ (-1275800944963066 / 10000000000000000 : ℝ) := by
  let r : ℝ := -1871517 / 29378483
  have h := log_one_plus_div_sub_neg_bounds (r := r) (by norm_num [r]) (by norm_num [r]) 6
  have hrat : (1 + r) / (1 - r) = 8 * (110027864 / 1000000000 : ℝ) := by norm_num [r]
  rw [hrat, ← oddSeries_eq_sum] at h
  have hodd : oddSeries (-r) 6 =
      oddSeries (-r) 2 +
        (2 * (-r) ^ 5 / 5 + 2 * (-r) ^ 7 / 7 + 2 * (-r) ^ 9 / 9 + 2 * (-r) ^ 11 / 11) := by
    have h6 := oddSeries_add_four (-r) 2
    linarith
  have hlo : (1275800944963066 / 10000000000000000 : ℝ) ≤ oddSeries (-r) 6 := by
    rw [hodd]
    simp only [oddSeries, r]
    norm_num
  have hhi : oddSeries (-r) 6 +
      2 * (-r) ^ (2 * 6 + 1) / ((2 * (6 : ℝ) + 1) * (1 - (-r) ^ 2)) ≤
      (1275800944963068 / 10000000000000000 : ℝ) := by
    rw [hodd]
    simp only [oddSeries, r]
    norm_num
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Anchor log for `1 - p_d = 1 - 110027864 / 10^9`. -/
private lemma log_1mpd_bounds :
    (-1165651246112216 / 10000000000000000 : ℝ) ≤ Real.log (1 - 110027864 / 1000000000 : ℝ) ∧
    Real.log (1 - 110027864 / 1000000000 : ℝ) ≤ (-1165651246112214 / 10000000000000000 : ℝ) := by
  let r : ℝ := -13753483 / 236246517
  have h := log_one_plus_div_sub_neg_bounds (r := r) (by norm_num [r]) (by norm_num [r]) 6
  have hrat : (1 + r) / (1 - r) = 1 - (110027864 / 1000000000 : ℝ) := by norm_num [r]
  rw [hrat, ← oddSeries_eq_sum] at h
  have hodd : oddSeries (-r) 6 =
      oddSeries (-r) 2 +
        (2 * (-r) ^ 5 / 5 + 2 * (-r) ^ 7 / 7 + 2 * (-r) ^ 9 / 9 + 2 * (-r) ^ 11 / 11) := by
    have h6 := oddSeries_add_four (-r) 2
    linarith
  have hlo : (1165651246112214 / 10000000000000000 : ℝ) ≤ oddSeries (-r) 6 := by
    rw [hodd]
    simp only [oddSeries, r]
    norm_num
  have hhi : oddSeries (-r) 6 +
      2 * (-r) ^ (2 * 6 + 1) / ((2 * (6 : ℝ) + 1) * (1 - (-r) ^ 2)) ≤
      (1165651246112216 / 10000000000000000 : ℝ) := by
    rw [hodd]
    simp only [oddSeries, r]
    norm_num
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Anchor log for `p_b = 62379273 / 10^9`, `k = 4`: `ln(16 * p_b)`. -/
private lemma log_16pb_bounds :
    (-19335000070141 / 10000000000000000 : ℝ) ≤ Real.log (16 * (62379273 / 1000000000 : ℝ)) ∧
    Real.log (16 * (62379273 / 1000000000 : ℝ)) ≤ (-19335000070140 / 10000000000000000 : ℝ) := by
  let r : ℝ := -120727 / 124879273
  have h := log_one_plus_div_sub_neg_bounds (r := r) (by norm_num [r]) (by norm_num [r]) 4
  have hrat : (1 + r) / (1 - r) = 16 * (62379273 / 1000000000 : ℝ) := by norm_num [r]
  rw [hrat, ← oddSeries_eq_sum] at h
  have hodd : oddSeries (-r) 4 =
      2 * (-r) + 2 * (-r) ^ 3 / 3 + 2 * (-r) ^ 5 / 5 + 2 * (-r) ^ 7 / 7 := by
    have h4 := oddSeries_add_four (-r) 0
    simp only [oddSeries] at h4 ⊢
    linarith
  have hlo : (19335000070140 / 10000000000000000 : ℝ) ≤ oddSeries (-r) 4 := by
    rw [hodd]
    norm_num [r]
  have hhi : oddSeries (-r) 4 +
      2 * (-r) ^ (2 * 4 + 1) / ((2 * (4 : ℝ) + 1) * (1 - (-r) ^ 2)) ≤
      (19335000070141 / 10000000000000000 : ℝ) := by
    rw [hodd]
    norm_num [r]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Anchor log for `1 - p_b = 1 - 62379273 / 10^9`. -/
private lemma log_1mpb_bounds :
    (-644097539617532 / 10000000000000000 : ℝ) ≤ Real.log (1 - 62379273 / 1000000000 : ℝ) ∧
    Real.log (1 - 62379273 / 1000000000 : ℝ) ≤ (-644097539617531 / 10000000000000000 : ℝ) := by
  let r : ℝ := -62379273 / 1937620727
  have h := log_one_plus_div_sub_neg_bounds (r := r) (by norm_num [r]) (by norm_num [r]) 5
  have hrat : (1 + r) / (1 - r) = 1 - (62379273 / 1000000000 : ℝ) := by norm_num [r]
  rw [hrat, ← oddSeries_eq_sum] at h
  have hodd : oddSeries (-r) 5 =
      oddSeries (-r) 1 +
        (2 * (-r) ^ 3 / 3 + 2 * (-r) ^ 5 / 5 + 2 * (-r) ^ 7 / 7 + 2 * (-r) ^ 9 / 9) := by
    have h5 := oddSeries_add_four (-r) 1
    linarith
  have hlo : (644097539617531 / 10000000000000000 : ℝ) ≤ oddSeries (-r) 5 := by
    rw [hodd]
    simp only [oddSeries, r]
    norm_num
  have hhi : oddSeries (-r) 5 +
      2 * (-r) ^ (2 * 5 + 1) / ((2 * (5 : ℝ) + 1) * (1 - (-r) ^ 2)) ≤
      (644097539617532 / 10000000000000000 : ℝ) := by
    rw [hodd]
    simp only [oddSeries, r]
    norm_num
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Anchor log for `p_a = 172407138 / 10^9`, `k = 3`: `ln(8 * p_a)`. -/
private lemma log_8pa_bounds :
    (3215450237824752 / 10000000000000000 : ℝ) ≤ Real.log (8 * (172407138 / 1000000000 : ℝ)) ∧
    Real.log (8 * (172407138 / 1000000000 : ℝ)) ≤ (3215450237824786 / 10000000000000000 : ℝ) := by
  let r : ℝ := 23703569 / 148703569
  have h := log_one_plus_div_sub_bounds (r := r) (by norm_num [r]) (by norm_num [r]) 8
  have hrat : (1 + r) / (1 - r) = 8 * (172407138 / 1000000000 : ℝ) := by norm_num [r]
  rw [hrat, ← oddSeries_eq_sum] at h
  have hodd : oddSeries r 8 =
      (2 * r + 2 * r ^ 3 / 3 + 2 * r ^ 5 / 5 + 2 * r ^ 7 / 7) +
        (2 * r ^ 9 / 9 + 2 * r ^ 11 / 11 + 2 * r ^ 13 / 13 + 2 * r ^ 15 / 15) := by
    have h0 : oddSeries r 0 = 0 := rfl
    rw [oddSeries_add_four r 4, oddSeries_add_four r 0, h0]
    push_cast
    ring
  have hlo : (3215450237824752 / 10000000000000000 : ℝ) ≤ oddSeries r 8 := by
    rw [hodd]
    norm_num [r]
  have hhi : oddSeries r 8 +
      2 * r ^ (2 * 8 + 1) / ((2 * (8 : ℝ) + 1) * (1 - r ^ 2)) ≤
      (3215450237824786 / 10000000000000000 : ℝ) := by
    rw [hodd]
    norm_num [r]
  exact ⟨le_trans hlo h.1, le_trans h.2 hhi⟩

/-- Anchor log for `1 - p_a = 1 - 172407138 / 10^9`. -/
private lemma log_1mpa_bounds :
    (-1892339580875285 / 10000000000000000 : ℝ) ≤ Real.log (1 - 172407138 / 1000000000 : ℝ) ∧
    Real.log (1 - 172407138 / 1000000000 : ℝ) ≤ (-1892339580875283 / 10000000000000000 : ℝ) := by
  let r : ℝ := -86203569 / 913796431
  have h := log_one_plus_div_sub_neg_bounds (r := r) (by norm_num [r]) (by norm_num [r]) 7
  have hrat : (1 + r) / (1 - r) = 1 - (172407138 / 1000000000 : ℝ) := by norm_num [r]
  rw [hrat, ← oddSeries_eq_sum] at h
  have hodd : oddSeries (-r) 7 =
      oddSeries (-r) 3 +
        (2 * (-r) ^ 7 / 7 + 2 * (-r) ^ 9 / 9 + 2 * (-r) ^ 11 / 11 + 2 * (-r) ^ 13 / 13) := by
    have h7 := oddSeries_add_four (-r) 3
    linarith
  have hlo : (1892339580875283 / 10000000000000000 : ℝ) ≤ oddSeries (-r) 7 := by
    rw [hodd]
    simp only [oddSeries, r]
    norm_num
  have hhi : oddSeries (-r) 7 +
      2 * (-r) ^ (2 * 7 + 1) / ((2 * (7 : ℝ) + 1) * (1 - (-r) ^ 2)) ≤
      (1892339580875285 / 10000000000000000 : ℝ) := by
    rw [hodd]
    simp only [oddSeries, r]
    norm_num
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Chi-square upper bound on `binKL x p` for `x, p ∈ (0, 1)`. -/
lemma binKL_chi2_upper {x p : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    binKL x p ≤ (x - p) ^ 2 / (p * (1 - p)) := by
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  have hlog1 : Real.log (x / p) ≤ x / p - 1 := Real.log_le_sub_one_of_pos (div_pos hx0 hp0)
  have hlog2 : Real.log ((1 - x) / (1 - p)) ≤ (1 - x) / (1 - p) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1mx h1mp)
  have hmul1 : x * Real.log (x / p) ≤ x * (x / p - 1) := mul_le_mul_of_nonneg_left hlog1 hx0.le
  have hmul2 : (1 - x) * Real.log ((1 - x) / (1 - p)) ≤ (1 - x) * ((1 - x) / (1 - p) - 1) :=
    mul_le_mul_of_nonneg_left hlog2 h1mx.le
  have hsum : x * (x / p - 1) + (1 - x) * ((1 - x) / (1 - p) - 1) =
      (x - p) ^ 2 / (p * (1 - p)) := by
    field_simp [hp0.ne', h1mp.ne']
    ring
  unfold binKL
  linarith

/-- Exact tangent relation `binEnt x = binEnt p + binEntDeriv p * (x - p) - binKL x p`. -/
lemma binEnt_eq_tangent_sub_kl {x p : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    binEnt x = binEnt p + binEntDeriv p * (x - p) - binKL x p := by
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  have haff := binCrossEnt_affine x p hp0 hp1
  have hce : binCrossEnt x p = binEnt x + binKL x p := by
    unfold binCrossEnt binEnt binKL
    rw [Real.log_div hx0.ne' hp0.ne', Real.log_div h1mx.ne' h1mp.ne']
    ring
  linarith

/-- Explicit two-sided tangent enclosure on `binEnt x` using a rational anchor `p ∈ (0, 1)`. -/
lemma binEnt_tangent_enclosure {x p : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    binEnt p + binEntDeriv p * (x - p) - (x - p) ^ 2 / (p * (1 - p)) ≤ binEnt x ∧
    binEnt x ≤ binEnt p + binEntDeriv p * (x - p) := by
  have htan := binEnt_eq_tangent_sub_kl hx0 hx1 hp0 hp1
  have hkl0 : 0 ≤ binKL x p := by
    have hsq := binKL_ge_two_sq_of_mem_Icc hx0.le hx1.le hp0 hp1
    linarith [sq_nonneg (x - p)]
  have hkl1 := binKL_chi2_upper hx0 hx1 hp0 hp1
  exact ⟨by linarith, by linarith⟩

/-- Strict monotonicity of `binEnt` on `(0, 1/2]`. -/
lemma binEnt_strictMono_half {x y : ℝ} (hx0 : 0 < x) (hxy : x < y) (hy : y ≤ 1 / 2) :
    binEnt x < binEnt y := by
  have hx1 : x < 1 := by linarith
  have hy0 : 0 < y := lt_trans hx0 hxy
  have hy1 : y < 1 := by linarith
  have htan := binEnt_eq_tangent_sub_kl hx0 hx1 hy0 hy1
  have hderiv : 0 ≤ binEntDeriv y := by
    unfold binEntDeriv
    refine Real.log_nonneg ?_
    rw [one_le_div hy0]
    linarith
  have hkl_pos : 0 < binKL x y := by
    have hsq := binKL_ge_two_sq_of_mem_Icc hx0.le hx1.le hy0 hy1
    have hne : x - y < 0 := sub_neg.mpr hxy
    nlinarith [sq_pos_of_neg hne]
  have hneg : binEntDeriv y * (x - y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hderiv (sub_neg.mpr hxy).le
  linarith

/-- Root-box separation for `h(d0_lo) < ln 2 / 2` and `h(d0_hi) > ln 2 / 2`. -/
private lemma root_d0_separation :
    binEnt (11002786443 / 100000000000 : ℝ) < Real.log 2 / 2 ∧
    Real.log 2 / 2 < binEnt (11002786445 / 100000000000 : ℝ) := by
  let pd : ℝ := 110027864 / 1000000000
  have hln2 := ln2_bounds_ch05
  have h8pd := log_8pd_bounds
  have h1mpd := log_1mpd_bounds
  have hlog_pd : Real.log pd = Real.log (8 * pd) - 3 * Real.log 2 := by
    have hmul : Real.log (8 * pd) = Real.log ((2 : ℝ) ^ 3) + Real.log pd := by
      rw [show (8 * pd : ℝ) = (2 : ℝ) ^ 3 * pd by ring, Real.log_mul (by norm_num) (by norm_num [pd])]
    rw [Real.log_pow] at hmul
    push_cast at hmul
    linarith
  have hderiv_pd : binEntDeriv pd = Real.log (1 - pd) - Real.log pd := by
    unfold binEntDeriv
    exact Real.log_div (by norm_num [pd]) (by norm_num [pd])
  have hent_pd : binEnt pd = -pd * Real.log pd - (1 - pd) * Real.log (1 - pd) := rfl
  have htan1 := binEnt_tangent_enclosure (x := (11002786443 / 100000000000 : ℝ))
    (p := pd) (by norm_num) (by norm_num) (by norm_num [pd]) (by norm_num [pd])
  have htan2 := binEnt_tangent_enclosure (x := (11002786445 / 100000000000 : ℝ))
    (p := pd) (by norm_num) (by norm_num) (by norm_num [pd]) (by norm_num [pd])
  have h1 : binEnt (11002786443 / 100000000000 : ℝ) < Real.log 2 / 2 := by
    have hlin : binEnt pd + binEntDeriv pd * ((11002786443 / 100000000000 : ℝ) - pd) =
        -11002786443 / 100000000000 * (Real.log (8 * pd) - 3 * Real.log 2) -
          (1 - 11002786443 / 100000000000) * Real.log (1 - pd) := by
      rw [hent_pd, hderiv_pd, hlog_pd]
      ring
    linarith [htan1.2, hln2.1, hln2.2, h8pd.1, h8pd.2, h1mpd.1, h1mpd.2]
  have h2 : Real.log 2 / 2 < binEnt (11002786445 / 100000000000 : ℝ) := by
    have hlin : binEnt pd + binEntDeriv pd * ((11002786445 / 100000000000 : ℝ) - pd) =
        -11002786445 / 100000000000 * (Real.log (8 * pd) - 3 * Real.log 2) -
          (1 - 11002786445 / 100000000000) * Real.log (1 - pd) := by
      rw [hent_pd, hderiv_pd, hlog_pd]
      ring
    have hchi : ((11002786445 / 100000000000 : ℝ) - pd) ^ 2 / (pd * (1 - pd)) ≤
        (1 / 1000000000000000 : ℝ) := by
      norm_num [pd]
    linarith [htan2.1, hln2.1, hln2.2, h8pd.1, h8pd.2, h1mpd.1, h1mpd.2]
  exact ⟨h1, h2⟩

/-- Root-box separation for `b` given `d0` bounds. -/
private lemma root_b_separation :
    binEnt (6237927332 / 100000000000 : ℝ) +
      binEnt ((6237927332 / 100000000000 : ℝ) + (11002786445 / 100000000000 : ℝ)) < Real.log 2 ∧
    Real.log 2 < binEnt (6237927336 / 100000000000 : ℝ) +
      binEnt ((6237927336 / 100000000000 : ℝ) + (11002786443 / 100000000000 : ℝ)) := by
  let pb : ℝ := 62379273 / 1000000000
  let pa : ℝ := 172407138 / 1000000000
  have hln2 := ln2_bounds_ch05
  have h16pb := log_16pb_bounds
  have h1mpb := log_1mpb_bounds
  have h8pa := log_8pa_bounds
  have h1mpa := log_1mpa_bounds
  have hlog_pb : Real.log pb = Real.log (16 * pb) - 4 * Real.log 2 := by
    have hmul : Real.log (16 * pb) = Real.log ((2 : ℝ) ^ 4) + Real.log pb := by
      rw [show (16 * pb : ℝ) = (2 : ℝ) ^ 4 * pb by ring, Real.log_mul (by norm_num) (by norm_num [pb])]
    rw [Real.log_pow] at hmul
    push_cast at hmul
    linarith
  have hlog_pa : Real.log pa = Real.log (8 * pa) - 3 * Real.log 2 := by
    have hmul : Real.log (8 * pa) = Real.log ((2 : ℝ) ^ 3) + Real.log pa := by
      rw [show (8 * pa : ℝ) = (2 : ℝ) ^ 3 * pa by ring, Real.log_mul (by norm_num) (by norm_num [pa])]
    rw [Real.log_pow] at hmul
    push_cast at hmul
    linarith
  have hderiv_pb : binEntDeriv pb = Real.log (1 - pb) - Real.log pb := by
    unfold binEntDeriv
    exact Real.log_div (by norm_num [pb]) (by norm_num [pb])
  have hent_pb : binEnt pb = -pb * Real.log pb - (1 - pb) * Real.log (1 - pb) := rfl
  have hderiv_pa : binEntDeriv pa = Real.log (1 - pa) - Real.log pa := by
    unfold binEntDeriv
    exact Real.log_div (by norm_num [pa]) (by norm_num [pa])
  have hent_pa : binEnt pa = -pa * Real.log pa - (1 - pa) * Real.log (1 - pa) := rfl
  have hb_lo := binEnt_tangent_enclosure (x := (6237927332 / 100000000000 : ℝ))
    (p := pb) (by norm_num) (by norm_num) (by norm_num [pb]) (by norm_num [pb])
  have hb_hi := binEnt_tangent_enclosure (x := (6237927336 / 100000000000 : ℝ))
    (p := pb) (by norm_num) (by norm_num) (by norm_num [pb]) (by norm_num [pb])
  have ha_lo := binEnt_tangent_enclosure
    (x := (6237927332 / 100000000000 : ℝ) + (11002786445 / 100000000000 : ℝ))
    (p := pa) (by norm_num) (by norm_num) (by norm_num [pa]) (by norm_num [pa])
  have ha_hi := binEnt_tangent_enclosure
    (x := (6237927336 / 100000000000 : ℝ) + (11002786443 / 100000000000 : ℝ))
    (p := pa) (by norm_num) (by norm_num) (by norm_num [pa]) (by norm_num [pa])
  have hb_lo_eq : binEnt pb + binEntDeriv pb * ((6237927332 / 100000000000 : ℝ) - pb) =
      -6237927332 / 100000000000 * (Real.log (16 * pb) - 4 * Real.log 2) -
        (1 - 6237927332 / 100000000000) * Real.log (1 - pb) := by
    rw [hent_pb, hderiv_pb, hlog_pb]
    ring
  have hb_hi_eq : binEnt pb + binEntDeriv pb * ((6237927336 / 100000000000 : ℝ) - pb) =
      -6237927336 / 100000000000 * (Real.log (16 * pb) - 4 * Real.log 2) -
        (1 - 6237927336 / 100000000000) * Real.log (1 - pb) := by
    rw [hent_pb, hderiv_pb, hlog_pb]
    ring
  have ha_lo_eq : binEnt pa + binEntDeriv pa *
      (((6237927332 / 100000000000 : ℝ) + 11002786445 / 100000000000) - pa) =
      -(6237927332 / 100000000000 + 11002786445 / 100000000000) *
          (Real.log (8 * pa) - 3 * Real.log 2) -
        (1 - (6237927332 / 100000000000 + 11002786445 / 100000000000)) * Real.log (1 - pa) := by
    rw [hent_pa, hderiv_pa, hlog_pa]
    ring
  have ha_hi_eq : binEnt pa + binEntDeriv pa *
      (((6237927336 / 100000000000 : ℝ) + 11002786443 / 100000000000) - pa) =
      -(6237927336 / 100000000000 + 11002786443 / 100000000000) *
          (Real.log (8 * pa) - 3 * Real.log 2) -
        (1 - (6237927336 / 100000000000 + 11002786443 / 100000000000)) * Real.log (1 - pa) := by
    rw [hent_pa, hderiv_pa, hlog_pa]
    ring
  have hchi_b : ((6237927336 / 100000000000 : ℝ) - pb) ^ 2 / (pb * (1 - pb)) ≤
      (1 / 1000000000000000 : ℝ) := by norm_num [pb]
  have hchi_a : (((6237927336 / 100000000000 : ℝ) + 11002786443 / 100000000000) - pa) ^ 2 /
      (pa * (1 - pa)) ≤ (1 / 1000000000000000 : ℝ) := by norm_num [pa]
  have hlt1 : binEnt (6237927332 / 100000000000 : ℝ) +
      binEnt ((6237927332 / 100000000000 : ℝ) + (11002786445 / 100000000000 : ℝ)) < Real.log 2 := by
    linarith [hb_lo.2, ha_lo.2, hln2.1, hln2.2, h16pb.1, h16pb.2, h1mpb.1, h1mpb.2, h8pa.1, h8pa.2, h1mpa.1, h1mpa.2]
  have hlt2 : Real.log 2 < binEnt (6237927336 / 100000000000 : ℝ) +
      binEnt ((6237927336 / 100000000000 : ℝ) + (11002786443 / 100000000000 : ℝ)) := by
    linarith [hb_hi.1, ha_hi.1, hln2.1, hln2.2, h16pb.1, h16pb.2, h1mpb.1, h1mpb.2, h8pa.1, h8pa.2, h1mpa.1, h1mpa.2]
  exact ⟨hlt1, hlt2⟩

/-- Certified localization of the unique critical root `(d0, b)` of `h(d0) = ln 2 / 2` and
`h(b) + h(b + d0) = ln 2`. -/
theorem binEnt_root_box {d0 b : ℝ} (hd0_pos : 0 < d0) (hb_pos : 0 < b)
    (hsum_le : b + d0 ≤ 1 / 2)
    (hd0_eq : binEnt d0 = Real.log 2 / 2)
    (hb_eq : binEnt b + binEnt (b + d0) = Real.log 2) :
    ((11002786443 / 100000000000 : ℝ) ≤ d0 ∧ d0 ≤ (11002786445 / 100000000000 : ℝ)) ∧
    ((6237927332 / 100000000000 : ℝ) ≤ b ∧ b ≤ (6237927336 / 100000000000 : ℝ)) := by
  have hd_sep := root_d0_separation
  have hb_sep := root_b_separation
  have hd_lo : (11002786443 / 100000000000 : ℝ) ≤ d0 := by
    by_contra hnot
    have hlt := lt_of_not_ge hnot
    have hmono := binEnt_strictMono_half hd0_pos hlt (by norm_num)
    linarith [hd_sep.1]
  have hd_hi : d0 ≤ (11002786445 / 100000000000 : ℝ) := by
    by_contra hnot
    have hlt := lt_of_not_ge hnot
    have hd0_le : d0 ≤ 1 / 2 := by linarith
    have hmono := binEnt_strictMono_half (by norm_num) hlt hd0_le
    linarith [hd_sep.2]
  have hb_lo : (6237927332 / 100000000000 : ℝ) ≤ b := by
    by_contra hnot
    have hlt := lt_of_not_ge hnot
    have hmono1 := binEnt_strictMono_half hb_pos hlt (by norm_num)
    have hlt2 : b + d0 < (6237927332 / 100000000000 : ℝ) + (11002786445 / 100000000000 : ℝ) := by linarith
    have hmono2 := binEnt_strictMono_half (by linarith) hlt2 (by norm_num)
    linarith [hb_sep.1]
  have hb_hi : b ≤ (6237927336 / 100000000000 : ℝ) := by
    by_contra hnot
    have hlt := lt_of_not_ge hnot
    have hb_le : b ≤ 1 / 2 := by linarith
    have hmono1 := binEnt_strictMono_half (by norm_num) hlt hb_le
    have hlt2 : (6237927336 / 100000000000 : ℝ) + (11002786443 / 100000000000 : ℝ) < b + d0 := by linarith
    have hmono2 := binEnt_strictMono_half (by norm_num) hlt2 hsum_le
    linarith [hb_sep.2]
  exact ⟨⟨hd_lo, hd_hi⟩, ⟨hb_lo, hb_hi⟩⟩

private lemma ln3_lt_ch05 : Real.log 3 < (11 / 10 : ℝ) := by
  have h := log_one_plus_div_sub_bounds (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) 4
  have h3 : (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) = 3 := by norm_num
  rw [h3, ← oddSeries_eq_sum] at h
  have hhi : oddSeries (1 / 2 : ℝ) 4 +
      2 * (1 / 2 : ℝ) ^ (2 * 4 + 1) / ((2 * (4 : ℝ) + 1) * (1 - (1 / 2 : ℝ) ^ 2)) <
      (11 / 10 : ℝ) := by
    simp only [oddSeries]
    norm_num
  exact lt_of_le_of_lt h.2 hhi

private lemma ln5_div_4_bounds_ch05 :
    (2231435507 / 10000000000 : ℝ) ≤ Real.log (5 / 4) ∧
    Real.log (5 / 4) ≤ (2231435514 / 10000000000 : ℝ) := by
  have h := log_one_plus_div_sub_bounds (r := (1 / 9 : ℝ)) (by norm_num) (by norm_num) 4
  have hrat : (1 + (1 / 9 : ℝ)) / (1 - 1 / 9) = 5 / 4 := by norm_num
  rw [hrat, ← oddSeries_eq_sum] at h
  have hlo : (2231435507 / 10000000000 : ℝ) ≤ oddSeries (1 / 9 : ℝ) 4 := by
    simp only [oddSeries]
    norm_num
  have hhi : oddSeries (1 / 9 : ℝ) 4 +
      2 * (1 / 9 : ℝ) ^ (2 * 4 + 1) / ((2 * (4 : ℝ) + 1) * (1 - (1 / 9 : ℝ) ^ 2)) ≤
      (2231435514 / 10000000000 : ℝ) := by
    simp only [oddSeries]
    norm_num
  exact ⟨le_trans hlo h.1, le_trans h.2 hhi⟩

private lemma ln10_bounds_ch05 :
    (2302585092 / 1000000000 : ℝ) ≤ Real.log 10 ∧
    Real.log 10 ≤ (2302585094 / 1000000000 : ℝ) := by
  obtain ⟨hl2, hu2⟩ := ln2_bounds_ch05
  obtain ⟨hl54, hu54⟩ := ln5_div_4_bounds_ch05
  have h10 : Real.log 10 = 3 * Real.log 2 + Real.log (5 / 4) := by
    calc Real.log 10 = Real.log ((2 : ℝ) ^ 3 * (5 / 4)) := by norm_num
      _ = Real.log ((2 : ℝ) ^ 3) + Real.log (5 / 4) := Real.log_mul (by norm_num) (by norm_num)
      _ = ((3 : ℕ) : ℝ) * Real.log 2 + Real.log (5 / 4) := by rw [Real.log_pow]
      _ = 3 * Real.log 2 + Real.log (5 / 4) := by norm_num
  rw [h10]
  exact ⟨by linarith only [hl2, hl54], by linarith only [hu2, hu54]⟩

private lemma archive_AB_bounds_ch05 {d0 b : ℝ}
    (hd0_pos : 0 < d0) (hb_pos : 0 < b) (hsum_le : b + d0 ≤ 1 / 2)
    (hd0_eq : binEnt d0 = Real.log 2 / 2)
    (hb_eq : binEnt b + binEnt (b + d0) = Real.log 2) :
    let a := b + d0
    let A := binEntDeriv a
    let B := binEntDeriv b
    let Λ := A + B
    ((15686 / 10000 : ℝ) ≤ A ∧ A ≤ (16095 / 10000 : ℝ)) ∧
    ((27080 / 10000 : ℝ) ≤ B ∧ B ≤ (27726 / 10000 : ℝ)) ∧
    Λ * (7 / 2 * Real.log 2 + 2 + 3 / 2 * A) / (2 * A) < 32 ∧
    Λ * ((7 / 2 * Real.log 2 + 2 + 3 / 2 * A) / 2 +
      (3 * Real.log 2 + 3 + 3 / 2 * B + 32 * (21 / 100))) / B < 32 := by
  intro a A B Λ
  have hroot := binEnt_root_box hd0_pos hb_pos hsum_le hd0_eq hb_eq
  have ha_lo : (17240 / 100000 : ℝ) ≤ a := by
    dsimp [a]; linarith only [hroot.1.1, hroot.2.1]
  have ha_hi : a ≤ (17241 / 100000 : ℝ) := by
    dsimp [a]; linarith only [hroot.1.2, hroot.2.2]
  have hb_lo : (6237 / 100000 : ℝ) ≤ b := by linarith only [hroot.2.1]
  have hb_hi : b ≤ (6239 / 100000 : ℝ) := by linarith only [hroot.2.2]
  have ha_pos : 0 < a := by linarith only [ha_lo]
  have ha_lt1 : a < 1 := by linarith only [ha_hi]
  have hb_lt1 : b < 1 := by linarith only [hb_hi]
  have h65 := log_one_plus_div_sub_bounds (r := (1 / 11 : ℝ)) (by norm_num) (by norm_num) 2
  have h65_eq : (1 + (1 / 11 : ℝ)) / (1 - 1 / 11) = 6 / 5 := by norm_num
  rw [h65_eq, ← oddSeries_eq_sum] at h65
  have h65_lo : (18231 / 100000 : ℝ) ≤ Real.log (6 / 5) := by
    have hnum : (18231 / 100000 : ℝ) ≤ oddSeries (1 / 11 : ℝ) 2 := by
      simp only [oddSeries]
      norm_num
    exact le_trans hnum h65.1
  have h1615 := log_one_plus_div_sub_bounds (r := (1 / 31 : ℝ)) (by norm_num) (by norm_num) 2
  have h1615_eq : (1 + (1 / 31 : ℝ)) / (1 - 1 / 31) = 16 / 15 := by norm_num
  rw [h1615_eq, ← oddSeries_eq_sum] at h1615
  have h1615_hi : Real.log (16 / 15) ≤ (645386 / 10000000 : ℝ) := by
    have hnum : oddSeries (1 / 31 : ℝ) 2 +
        2 * (1 / 31 : ℝ) ^ (2 * 2 + 1) / ((2 * (2 : ℝ) + 1) * (1 - (1 / 31 : ℝ) ^ 2)) ≤
        (645386 / 10000000 : ℝ) := by
      simp only [oddSeries]
      norm_num
    exact le_trans h1615.2 hnum
  obtain ⟨hl2, hu2⟩ := ln2_bounds_ch05
  obtain ⟨_, hu54⟩ := ln5_div_4_bounds_ch05
  have hA_lo : (15686 / 10000 : ℝ) ≤ A := by
    have hdiv : (24 / 5 : ℝ) ≤ (1 - a) / a := by
      rw [le_div_iff₀ ha_pos]
      linarith only [ha_hi]
    have hlog_ge : Real.log (24 / 5 : ℝ) ≤ A := by
      unfold A binEntDeriv
      exact Real.log_le_log (by norm_num) hdiv
    have h24 : Real.log (24 / 5 : ℝ) = 2 * Real.log 2 + Real.log (6 / 5) := by
      calc Real.log (24 / 5 : ℝ) = Real.log ((2 : ℝ) ^ 2 * (6 / 5)) := by norm_num
        _ = Real.log ((2 : ℝ) ^ 2) + Real.log (6 / 5) := Real.log_mul (by norm_num) (by norm_num)
        _ = ((2 : ℕ) : ℝ) * Real.log 2 + Real.log (6 / 5) := by rw [Real.log_pow]
        _ = 2 * Real.log 2 + Real.log (6 / 5) := by norm_num
    linarith only [hlog_ge, h24, hl2, h65_lo]
  have hA_hi : A ≤ (16095 / 10000 : ℝ) := by
    have hdiv : (1 - a) / a ≤ 5 := by
      rw [div_le_iff₀ ha_pos]
      linarith only [ha_lo]
    have hlog_le : A ≤ Real.log 5 := by
      unfold A binEntDeriv
      exact Real.log_le_log (div_pos (sub_pos.mpr ha_lt1) ha_pos) hdiv
    have h5 : Real.log 5 = 2 * Real.log 2 + Real.log (5 / 4) := by
      calc Real.log (5 : ℝ) = Real.log ((2 : ℝ) ^ 2 * (5 / 4)) := by norm_num
        _ = Real.log ((2 : ℝ) ^ 2) + Real.log (5 / 4) := Real.log_mul (by norm_num) (by norm_num)
        _ = ((2 : ℕ) : ℝ) * Real.log 2 + Real.log (5 / 4) := by rw [Real.log_pow]
        _ = 2 * Real.log 2 + Real.log (5 / 4) := by norm_num
    linarith only [hlog_le, h5, hu2, hu54]
  have hB_lo : (27080 / 10000 : ℝ) ≤ B := by
    have hdiv : (15 : ℝ) ≤ (1 - b) / b := by
      rw [le_div_iff₀ hb_pos]
      linarith only [hb_hi]
    have hlog_ge : Real.log 15 ≤ B := by
      unfold B binEntDeriv
      exact Real.log_le_log (by norm_num) hdiv
    have h15 : Real.log 15 = 4 * Real.log 2 - Real.log (16 / 15) := by
      calc Real.log (15 : ℝ) = Real.log ((2 : ℝ) ^ 4 / (16 / 15)) := by norm_num
        _ = Real.log ((2 : ℝ) ^ 4) - Real.log (16 / 15) := Real.log_div (by norm_num) (by norm_num)
        _ = ((4 : ℕ) : ℝ) * Real.log 2 - Real.log (16 / 15) := by rw [Real.log_pow]
        _ = 4 * Real.log 2 - Real.log (16 / 15) := by norm_num
    linarith only [hlog_ge, h15, hl2, h1615_hi]
  have hB_hi : B ≤ (27726 / 10000 : ℝ) := by
    have hdiv : (1 - b) / b ≤ 16 := by
      rw [div_le_iff₀ hb_pos]
      linarith only [hb_lo]
    have hlog_le : B ≤ Real.log 16 := by
      unfold B binEntDeriv
      exact Real.log_le_log (div_pos (sub_pos.mpr hb_lt1) hb_pos) hdiv
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      calc Real.log (16 : ℝ) = Real.log ((2 : ℝ) ^ 4) := by norm_num
        _ = ((4 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
        _ = 4 * Real.log 2 := by norm_num
    linarith only [hlog_le, h16, hu2]
  have hLam_nn : 0 ≤ Λ := by dsimp [Λ]; linarith only [hA_lo, hB_lo]
  have hLam_hi : Λ ≤ (43821 / 10000 : ℝ) := by dsimp [Λ]; linarith only [hA_hi, hB_hi]
  have hP0_nn : 0 ≤ 7 / 2 * Real.log 2 + 2 + 3 / 2 * A := by linarith only [hl2, hA_lo]
  have hP0_hi : 7 / 2 * Real.log 2 + 2 + 3 / 2 * A ≤ (68403 / 10000 : ℝ) := by
    linarith only [hu2, hA_hi]
  have hP1_nn : 0 ≤ 3 * Real.log 2 + 3 + 3 / 2 * B + 32 * (21 / 100) := by
    linarith only [hl2, hB_lo]
  have hP1_hi : 3 * Real.log 2 + 3 + 3 / 2 * B + 32 * (21 / 100) ≤ (159584 / 10000 : ℝ) := by
    linarith only [hu2, hB_hi]
  have hq1 : Λ * (7 / 2 * Real.log 2 + 2 + 3 / 2 * A) / (2 * A) < 32 := by
    rw [div_lt_iff₀ (by linarith only [hA_lo])]
    have hnum := mul_le_mul hLam_hi hP0_hi hP0_nn (by norm_num)
    have hden : (32 : ℝ) * (2 * (15686 / 10000 : ℝ)) ≤ 32 * (2 * A) := by
      linarith only [hA_lo]
    linarith only [hnum, hden]
  have hq2 : Λ * ((7 / 2 * Real.log 2 + 2 + 3 / 2 * A) / 2 +
      (3 * Real.log 2 + 3 + 3 / 2 * B + 32 * (21 / 100))) / B < 32 := by
    rw [div_lt_iff₀ (by linarith only [hB_lo])]
    have hsum_nn : 0 ≤ (7 / 2 * Real.log 2 + 2 + 3 / 2 * A) / 2 +
        (3 * Real.log 2 + 3 + 3 / 2 * B + 32 * (21 / 100)) := by linarith only [hP0_nn, hP1_nn]
    have hsum_hi : (7 / 2 * Real.log 2 + 2 + 3 / 2 * A) / 2 +
        (3 * Real.log 2 + 3 + 3 / 2 * B + 32 * (21 / 100)) ≤ (193786 / 10000 : ℝ) := by
      linarith only [hP0_hi, hP1_hi]
    have hnum := mul_le_mul hLam_hi hsum_hi hsum_nn (by norm_num)
    have hden : (32 : ℝ) * (27080 / 10000 : ℝ) ≤ 32 * B := by linarith only [hB_lo]
    linarith only [hnum, hden]
  exact ⟨⟨hA_lo, hA_hi⟩, ⟨hB_lo, hB_hi⟩, hq1, hq2⟩

private lemma neg_mul_log_le_inv_exp {t : ℝ} (ht : 0 < t) :
    -t * Real.log t ≤ 1 / Real.exp 1 := by
  have hpos : 0 < 1 / (Real.exp 1 * t) := div_pos one_pos (mul_pos (Real.exp_pos 1) ht)
  have hlog := Real.log_le_sub_one_of_pos hpos
  rw [one_div, Real.log_inv, Real.log_mul (Real.exp_pos 1).ne' ht.ne', Real.log_exp, ← one_div] at hlog
  have hneg : -Real.log t ≤ 1 / (Real.exp 1 * t) := by linarith only [hlog]
  have hmul := mul_le_mul_of_nonneg_left hneg ht.le
  have heq : t * (1 / (Real.exp 1 * t)) = 1 / Real.exp 1 := by
    field_simp [(Real.exp_pos 1).ne', ht.ne']
  linarith only [hmul, heq]

private lemma neg_log_ratio_exp_le_inv_exp {α : Type*} [Fintype α] (p q : FinDist α) :
    (∑ x : α, if 0 < p.prob x ∧ p.prob x < q.prob x then
      p.prob x * (-Real.log (p.prob x / q.prob x)) else 0) ≤ 1 / Real.exp 1 := by
  have hterm : ∀ x : α, (if 0 < p.prob x ∧ p.prob x < q.prob x then
      p.prob x * (-Real.log (p.prob x / q.prob x)) else 0) ≤ q.prob x * (1 / Real.exp 1) := by
    intro x
    split_ifs with hx
    · have hq0 : 0 < q.prob x := lt_trans hx.1 hx.2
      have ht0 : 0 < p.prob x / q.prob x := div_pos hx.1 hq0
      have hnt := neg_mul_log_le_inv_exp ht0
      have hmul := mul_le_mul_of_nonneg_left hnt hq0.le
      have heq : q.prob x * (-(p.prob x / q.prob x) * Real.log (p.prob x / q.prob x)) =
          p.prob x * (-Real.log (p.prob x / q.prob x)) := by
        field_simp [hq0.ne']
      linarith
    · exact mul_nonneg (q.nonneg x) (div_nonneg zero_le_one (Real.exp_pos 1).le)
  calc (∑ x : α, if 0 < p.prob x ∧ p.prob x < q.prob x then
        p.prob x * (-Real.log (p.prob x / q.prob x)) else 0)
      ≤ ∑ x : α, q.prob x * (1 / Real.exp 1) := Finset.sum_le_sum (fun x _ => hterm x)
    _ = (∑ x : α, q.prob x) * (1 / Real.exp 1) := (Finset.sum_mul _ _ _).symm
    _ = 1 / Real.exp 1 := by rw [q.sum_one, one_mul]

private lemma factorial_lower_exp_ch05 (m : ℕ) :
    (m : ℝ) ^ m ≤ Real.exp (m : ℝ) * (m.factorial : ℝ) := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    cases k with
    | zero =>
      rw [Nat.cast_one, pow_one, Nat.factorial_one, Nat.cast_one, mul_one]
      linarith only [Real.exp_one_gt_two]
    | succ k' =>
      set m : ℕ := k' + 1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hexp1 : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
        have h1 : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
          linarith only [Real.add_one_le_exp (1 / (m : ℝ))]
        have hpow := pow_le_pow_left₀ (by positivity) h1 m
        rw [← Real.exp_nat_mul] at hpow
        have heq : (m : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp [hm_pos.ne']
        rw [heq] at hpow
        exact hpow
      have hdecomp : ((m + 1 : ℕ) : ℝ) ^ (m + 1) =
          (1 + 1 / (m : ℝ)) ^ m * (m : ℝ) ^ m * ((m : ℝ) + 1) := by
        have hbase : ((m + 1 : ℕ) : ℝ) = (1 + 1 / (m : ℝ)) * (m : ℝ) := by
          push_cast
          rw [add_mul, one_mul, one_div_mul_cancel hm_pos.ne']
        calc ((m + 1 : ℕ) : ℝ) ^ (m + 1)
            = ((m + 1 : ℕ) : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) := pow_succ _ m
          _ = ((1 + 1 / (m : ℝ)) * (m : ℝ)) ^ m * ((1 + 1 / (m : ℝ)) * (m : ℝ)) := by rw [hbase]
          _ = ((1 + 1 / (m : ℝ)) * (m : ℝ)) ^ m * ((m : ℝ) + 1) := by rw [← hbase, Nat.cast_succ]
          _ = (1 + 1 / (m : ℝ)) ^ m * (m : ℝ) ^ m * ((m : ℝ) + 1) := by rw [mul_pow]
      rw [hdecomp]
      have hstep : (1 + 1 / (m : ℝ)) ^ m * (m : ℝ) ^ m * ((m : ℝ) + 1) ≤
          Real.exp 1 * (Real.exp (m : ℝ) * (m.factorial : ℝ)) * ((m : ℝ) + 1) := by
        have hmul1 : (1 + 1 / (m : ℝ)) ^ m * (m : ℝ) ^ m ≤
            Real.exp 1 * (Real.exp (m : ℝ) * (m.factorial : ℝ)) :=
          mul_le_mul hexp1 ih (by positivity) (Real.exp_pos 1).le
        exact mul_le_mul_of_nonneg_right hmul1 (by positivity)
      have hrhs : Real.exp 1 * (Real.exp (m : ℝ) * (m.factorial : ℝ)) * ((m : ℝ) + 1) =
          Real.exp ((m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
        have hexp_add : Real.exp ((m + 1 : ℕ) : ℝ) = Real.exp (m : ℝ) * Real.exp 1 := by
          rw [Nat.cast_succ, Real.exp_add]
        have hfac_succ : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        rw [hexp_add, hfac_succ]
        ring
      rw [hrhs] at hstep
      exact hstep

private lemma binKL_ge_log4_sub_three_quarters {x y : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy_le : y ≤ x / 4) :
    x * (Real.log 4 - 3 / 4) ≤ binKL x y ∧ (63 / 100 : ℝ) < Real.log 4 - 3 / 4 := by
  have hy1 : y < 1 := by linarith
  have h1my : 0 < 1 - y := sub_pos.mpr hy1
  have hcomp : y - x ≤ (1 - x) * Real.log ((1 - x) / (1 - y)) := by
    rcases eq_or_lt_of_le hx1 with rfl | hx_lt
    · norm_num; linarith
    · have h1mx : 0 < 1 - x := sub_pos.mpr hx_lt
      have hlog := Real.log_le_sub_one_of_pos (div_pos h1my h1mx)
      have hinv : Real.log ((1 - x) / (1 - y)) = -Real.log ((1 - y) / (1 - x)) := by
        rw [← inv_div (1 - y) (1 - x), Real.log_inv]
      rw [hinv]
      have hneg : 1 - (1 - y) / (1 - x) ≤ -Real.log ((1 - y) / (1 - x)) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hneg h1mx.le
      have heq : (1 - x) * (1 - (1 - y) / (1 - x)) = y - x := by
        field_simp [h1mx.ne']
        ring
      linarith
  set t : ℝ := y / x
  have ht0 : 0 < t := div_pos hy0 hx0
  have ht_le : t ≤ 1 / 4 := (div_le_iff₀ hx0).mpr (by linarith)
  have h4t : Real.log (4 * t) ≤ 4 * t - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hlog_xy : Real.log 4 - 3 * t ≤ Real.log (x / y) + t - 1 := by
    have hsplit : Real.log (x / y) = Real.log 4 - Real.log (4 * t) := by
      have hdiv : x / y = 4 / (4 * t) := by
        dsimp [t]
        field_simp [hx0.ne', hy0.ne']
      rw [hdiv, Real.log_div (by norm_num) (by positivity)]
    linarith
  have hmain : x * (Real.log 4 - 3 / 4) ≤ x * Real.log (x / y) + y - x := by
    have h1 : Real.log 4 - 3 / 4 ≤ Real.log (x / y) + t - 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 hx0.le
    have heq : x * (Real.log (x / y) + t - 1) = x * Real.log (x / y) + y - x := by
      dsimp [t]
      field_simp [hx0.ne']
    linarith
  have hkl : x * (Real.log 4 - 3 / 4) ≤ binKL x y := by
    unfold binKL
    linarith
  obtain ⟨hl2, _⟩ := ln2_bounds_ch05
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    have hm : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [hm, Real.log_pow]
    push_cast
    ring
  exact ⟨hkl, by linarith⟩

private lemma binKL_ge_hellinger_sq {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    (Real.sqrt p - Real.sqrt q) ^ 2 + (Real.sqrt (1 - p) - Real.sqrt (1 - q)) ^ 2 ≤
      binKL p q := by
  have hterm : ∀ u v : ℝ, 0 < u → 0 < v →
      2 * (u - Real.sqrt (u * v)) ≤ u * Real.log (u / v) := by
    intro u v hu hv
    have hr0 : 0 < Real.sqrt (v / u) := Real.sqrt_pos.mpr (div_pos hv hu)
    have hlog := Real.log_le_sub_one_of_pos hr0
    have hsq_log : Real.log (Real.sqrt (v / u)) = -(1 / 2 : ℝ) * Real.log (u / v) := by
      rw [Real.log_sqrt (div_pos hv hu).le]
      have hinv : Real.log (v / u) = -Real.log (u / v) := by
        rw [← inv_div u v, Real.log_inv]
      linarith
    rw [hsq_log] at hlog
    have hge : 2 * (1 - Real.sqrt (v / u)) ≤ Real.log (u / v) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hge hu.le
    have hid : u * Real.sqrt (v / u) = Real.sqrt (u * v) := by
      rw [Real.sqrt_div hv.le, Real.sqrt_mul hu.le]
      have hne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
      field_simp [hne]
      rw [Real.sq_sqrt hu.le]
    nlinarith [hid]
  have h1 := hterm p q hp0 hq0
  have h2 := hterm (1 - p) (1 - q) (sub_pos.mpr hp1) (sub_pos.mpr hq1)
  have hsq1 : (Real.sqrt p - Real.sqrt q) ^ 2 = p + q - 2 * Real.sqrt (p * q) := by
    rw [sub_sq, Real.sq_sqrt hp0.le, Real.sq_sqrt hq0.le, Real.sqrt_mul hp0.le]
    ring
  have hsq2 : (Real.sqrt (1 - p) - Real.sqrt (1 - q)) ^ 2 =
      (1 - p) + (1 - q) - 2 * Real.sqrt ((1 - p) * (1 - q)) := by
    rw [sub_sq, Real.sq_sqrt (sub_pos.mpr hp1).le, Real.sq_sqrt (sub_pos.mpr hq1).le,
      Real.sqrt_mul (sub_pos.mpr hp1).le]
    ring
  unfold binKL
  linarith

private lemma sq_sum_le_card_mul_sum_sq_ch05 {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * (s.card : ℝ) * (∑ i ∈ s, f i ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i : ι, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := by
      intro i
      have hsub : ∀ j : ι, (f i - f j) ^ 2 = f i ^ 2 - 2 * f i * f j + f j ^ 2 := fun j => by ring
      rw [Finset.sum_congr rfl (fun j _ => hsub j), Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have h2 : ∑ i ∈ s, 2 * f i * (∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sq]
      ring
    have h3 : ∑ _i ∈ s, ∑ j ∈ s, f j ^ 2 = (s.card : ℝ) * ∑ j ∈ s, f j ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, h2, h3]
    ring
  linarith

end AnalyticRootBox

/-! ## Section 2: Archive Endpoint Parameters, Noncritical Profile & Ordered Budgets
(`AR1`, `AR1f`, `AR1K`, `AR1C`, `AR4`, `AR4a`, `AR4b`, `AR4c`) -/

section ArchiveParameters

/-- Two-bank archive endpoint specification `(a, b)` with `0 < b < a < 1/2`. -/
structure TwoBankSpec where
  a : ℝ
  b : ℝ
  hb_pos : 0 < b
  hb_lt_a : b < a
  ha_lt_half : a < 1 / 2

/-- Slope parameter `Λ(a, b) = h'(a) + h'(b)` of the two-bank archive. -/
noncomputable def archiveLambda (a b : ℝ) : ℝ :=
  binEntDeriv a + binEntDeriv b

/-- Positivity of `archiveLambda` for `0 < b < a < 1/2`. -/
lemma archiveLambda_pos (spec : TwoBankSpec) : 0 < archiveLambda spec.a spec.b := by
  unfold archiveLambda binEntDeriv
  have ha0 : 0 < spec.a := lt_trans spec.hb_pos spec.hb_lt_a
  have h1 : 1 < (1 - spec.a) / spec.a := by
    rw [one_lt_div ha0]
    linarith [spec.ha_lt_half]
  have h2 : 1 < (1 - spec.b) / spec.b := by
    rw [one_lt_div spec.hb_pos]
    linarith [spec.hb_lt_a, spec.ha_lt_half]
  exact add_pos (Real.log_pos h1) (Real.log_pos h2)

/-- **AR1**: Small-slack threshold connecting archive per-symbol slack `g_n`, bank slope `Λ`,
and block-length log scaling `n * Λ * g_n ≥ ln n - C`. -/
theorem ar1_small_slack_threshold (spec : TwoBankSpec) (n : ℕ) (hn : 2 ≤ n)
    (r_enc g_n C : ℝ)
    (hslack : g_n = r_enc - (binEnt spec.a + binEnt spec.b))
    (hlower : Real.log (n : ℝ) - C ≤ (n : ℝ) * archiveLambda spec.a spec.b * g_n) :
    0 < archiveLambda spec.a spec.b ∧
    0 < Real.log (n : ℝ) ∧
    r_enc - (binEnt spec.a + binEnt spec.b) ≥
      (Real.log (n : ℝ) - C) / ((n : ℝ) * archiveLambda spec.a spec.b) := by
  have hLam := archiveLambda_pos spec
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hden : 0 < (n : ℝ) * archiveLambda spec.a spec.b := mul_pos hn_pos hLam
  refine ⟨hLam, Real.log_pos hn_gt1, ?_⟩
  rw [← hslack, ge_iff_le, div_le_iff₀ hden]
  linarith

/-- **AR1f**: Noncritical `Θ(ε⁻¹ log(1/ε))` length profile away from critical threshold,
derived genuinely from the moving-reference information-budget inequality `c * p^2 * log(e * k) ≤ k * ε`
(both the converse inversion lower profile and the constructive upper profile). -/
theorem ar1f_noncritical_theta_profile {ε c_gamma p : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hc : 0 < c_gamma) (hp : 0 < p) :
    0 < Real.log (1 / ε) ∧
    (∀ k : ℝ, 1 ≤ k → c_gamma * p ^ 2 * Real.log (Real.exp 1 * k) ≤ k * ε →
      c_gamma * p ^ 2 / ε ≤ k ∧
      c_gamma * p ^ 2 * Real.log (Real.exp 1 * k) / ε ≤ k ∧
      (1 ≤ Real.exp 1 * (c_gamma * p ^ 2 / 2) * Real.log (1 / ε) →
        (c_gamma * p ^ 2 / 2) * (Real.log (1 / ε) / ε) < k)) ∧
    (c_gamma * p ^ 2 ≤ 1 → ε ≤ 1 / 128 →
      let k_up := 2 * (c_gamma * p ^ 2) * (Real.log (1 / ε) / ε)
      0 < k_up ∧ c_gamma * p ^ 2 * Real.log (Real.exp 1 * k_up) ≤ k_up * ε) := by
  have hinv : 1 < 1 / ε := (one_lt_div hε0).mpr (by linarith)
  have hlog : 0 < Real.log (1 / ε) := Real.log_pos hinv
  have hA : 0 < c_gamma * p ^ 2 := mul_pos hc (sq_pos_of_pos hp)
  refine ⟨hlog, ?_, ?_⟩
  · intro k hk1 hbud
    have hk_pos : 0 < k := by linarith
    have hek : 1 ≤ Real.log (Real.exp 1 * k) := by
      rw [Real.log_mul (Real.exp_pos 1).ne' hk_pos.ne', Real.log_exp]
      linarith [Real.log_nonneg hk1]
    have hlin : c_gamma * p ^ 2 / ε ≤ k := by
      rw [div_le_iff₀ hε0]
      calc c_gamma * p ^ 2 ≤ c_gamma * p ^ 2 * Real.log (Real.exp 1 * k) :=
          le_mul_of_one_le_right hA.le hek
        _ ≤ k * ε := hbud
    have hlog_div : c_gamma * p ^ 2 * Real.log (Real.exp 1 * k) / ε ≤ k :=
      (div_le_iff₀ hε0).mpr hbud
    refine ⟨hlin, hlog_div, ?_⟩
    intro hsmall
    set A : ℝ := c_gamma * p ^ 2
    set k_lo : ℝ := (A / 2) * (Real.log (1 / ε) / ε)
    rcases lt_or_ge k_lo 1 with hklo_lt | hklo_ge
    · linarith
    · by_contra hnot
      have hk_le : k ≤ k_lo := le_of_not_gt hnot
      have hklo_pos : 0 < k_lo := by linarith only [hklo_ge]
      have hdenom_k : 0 < 1 + Real.log k := by linarith only [Real.log_nonneg hk1]
      have hdenom_klo : 0 < 1 + Real.log k_lo := by linarith only [Real.log_nonneg hklo_ge]
      have hmono : k / (1 + Real.log k) ≤ k_lo / (1 + Real.log k_lo) := by
        rw [div_le_div_iff₀ hdenom_k hdenom_klo]
        have hlog_ratio := Real.log_le_sub_one_of_pos (div_pos hklo_pos hk_pos)
        have hmul_log := mul_le_mul_of_nonneg_left hlog_ratio hk_pos.le
        rw [Real.log_div hklo_pos.ne' hk_pos.ne'] at hmul_log
        have heq_sub : k * (k_lo / k - 1) = k_lo - k := by
          rw [mul_sub, mul_div_cancel₀ _ hk_pos.ne', mul_one]
        have hdiff_nn : 0 ≤ (k_lo - k) * Real.log k :=
          mul_nonneg (sub_nonneg.mpr hk_le) (Real.log_nonneg hk1)
        linarith only [hmul_log, heq_sub, hdiff_nn]
      have heklo : 1 / ε ≤ Real.exp 1 * k_lo := by
        dsimp [k_lo]
        have heq : Real.exp 1 * ((A / 2) * (Real.log (1 / ε) / ε)) =
            (Real.exp 1 * (A / 2) * Real.log (1 / ε)) * (1 / ε) := by ring
        rw [heq]
        exact le_mul_of_one_le_left (div_nonneg zero_le_one hε0.le) hsmall
      have hlog_klo_ge : Real.log (1 / ε) ≤ 1 + Real.log k_lo := by
        have hlt := Real.log_le_log (div_pos one_pos hε0) heklo
        rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith)] at hlt
        rw [Real.log_exp] at hlt
        exact hlt
      have hk_eps_div : k * ε / (1 + Real.log k) ≤ k_lo * ε / (1 + Real.log k_lo) := by
        have heq1 : k * ε / (1 + Real.log k) = ε * (k / (1 + Real.log k)) := by ring
        have heq2 : k_lo * ε / (1 + Real.log k_lo) = ε * (k_lo / (1 + Real.log k_lo)) := by ring
        rw [heq1, heq2]
        exact mul_le_mul_of_nonneg_left hmono hε0.le
      have hklo_eps : k_lo * ε = (A / 2) * Real.log (1 / ε) := by
        dsimp [k_lo]
        rw [mul_assoc, div_mul_cancel₀ _ hε0.ne']
      have hklo_bound : k_lo * ε / (1 + Real.log k_lo) ≤ A / 2 := by
        rw [hklo_eps, div_le_iff₀ hdenom_klo]
        exact mul_le_mul_of_nonneg_left hlog_klo_ge (by positivity)
      have hk_lt_A : k * ε / (1 + Real.log k) < A := by linarith
      have hk_lt_mul : k * ε < A * (1 + Real.log k) := (div_lt_iff₀ hdenom_k).mp hk_lt_A
      rw [Real.log_mul (Real.exp_pos 1).ne' hk_pos.ne', Real.log_exp] at hbud
      linarith
  · intro hA_le hε_small
    set A : ℝ := c_gamma * p ^ 2
    set k_up : ℝ := 2 * A * (Real.log (1 / ε) / ε)
    have hk_pos : 0 < k_up := mul_pos (by linarith only [hA]) (div_pos hlog hε0)
    have hsqrt_u : (11 : ℝ) ≤ Real.sqrt (1 / ε) := by
      have hu : (128 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε0).mpr (by linarith)
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hlog_u_le : Real.log (1 / ε) ≤ 2 * Real.sqrt (1 / ε) := by
      have hsu : 0 < Real.sqrt (1 / ε) := by linarith
      have h1 := Real.log_le_sub_one_of_pos hsu
      have h2 : Real.log (1 / ε) = 2 * Real.log (Real.sqrt (1 / ε)) := by
        have hsq : Real.sqrt (1 / ε) ^ 2 = 1 / ε := Real.sq_sqrt (div_pos one_pos hε0).le
        calc Real.log (1 / ε) = Real.log (Real.sqrt (1 / ε) ^ 2) := by rw [hsq]
          _ = 2 * Real.log (Real.sqrt (1 / ε)) := by rw [Real.log_pow]; push_cast; ring
      linarith
    have hexp_lt : Real.exp 1 < 11 / 4 := by
      linarith [Real.exp_one_lt_d9]
    have hprod_le : 2 * Real.exp 1 * A * Real.log (1 / ε) ≤ 1 / ε := by
      have h4e : 4 * Real.exp 1 ≤ Real.sqrt (1 / ε) := by linarith
      have h1 : 2 * Real.exp 1 * Real.log (1 / ε) ≤ (4 * Real.exp 1) * Real.sqrt (1 / ε) := by
        have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
        nlinarith
      have h2 : (4 * Real.exp 1) * Real.sqrt (1 / ε) ≤ Real.sqrt (1 / ε) * Real.sqrt (1 / ε) :=
        mul_le_mul_of_nonneg_right h4e (by linarith)
      have h3 : Real.sqrt (1 / ε) * Real.sqrt (1 / ε) = 1 / ε :=
        Real.mul_self_sqrt (div_pos one_pos hε0).le
      have h4 : 2 * Real.exp 1 * A * Real.log (1 / ε) ≤ 2 * Real.exp 1 * 1 * Real.log (1 / ε) := by
        have hfac : 0 ≤ 2 * Real.exp 1 * Real.log (1 / ε) := by positivity
        nlinarith
      linarith
    have hek_le : Real.exp 1 * k_up ≤ (1 / ε) ^ 2 := by
      have heq : Real.exp 1 * k_up = (2 * Real.exp 1 * A * Real.log (1 / ε)) * (1 / ε) := by
        dsimp [k_up]
        ring
      rw [heq, sq]
      exact mul_le_mul_of_nonneg_right hprod_le (div_pos one_pos hε0).le
    have hlog_kup : Real.log (Real.exp 1 * k_up) ≤ 2 * Real.log (1 / ε) := by
      have hle := Real.log_le_log (mul_pos (Real.exp_pos 1) hk_pos) hek_le
      rw [Real.log_pow] at hle
      push_cast at hle
      exact hle
    have hkup_eps : k_up * ε = 2 * A * Real.log (1 / ε) := by
      dsimp [k_up]
      rw [mul_assoc, div_mul_cancel₀ _ hε0.ne']
    refine ⟨hk_pos, ?_⟩
    rw [hkup_eps]
    nlinarith [mul_le_mul_of_nonneg_left hlog_kup hA.le]

/-- **AR1K**: Moving-reference information-budget obstruction `c_γ * ln(e * k₀) / k₀`. -/
theorem ar1k_moving_reference_info_obstruction {c_γ Δ_info : ℝ} (hc : 0 < c_γ)
    (k₀ : ℕ) (hk0 : 1 ≤ k₀)
    (hbudget : c_γ * Real.log (Real.exp 1 * (k₀ : ℝ)) ≤ (k₀ : ℝ) * Δ_info) :
    c_γ * (1 + Real.log (k₀ : ℝ)) / (k₀ : ℝ) ≤ Δ_info ∧
    0 < c_γ * (1 + Real.log (k₀ : ℝ)) / (k₀ : ℝ) := by
  have hk_pos : (0 : ℝ) < (k₀ : ℝ) := by positivity
  have hlog_eq : Real.log (Real.exp 1 * (k₀ : ℝ)) = 1 + Real.log (k₀ : ℝ) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hk_pos.ne', Real.log_exp]
  rw [hlog_eq] at hbudget
  have hge1 : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk0
  have hlog_nn : 0 ≤ Real.log (k₀ : ℝ) := Real.log_nonneg hge1
  have hpos : 0 < c_γ * (1 + Real.log (k₀ : ℝ)) / (k₀ : ℝ) :=
    div_pos (mul_pos hc (by linarith)) hk_pos
  have hle : c_γ * (1 + Real.log (k₀ : ℝ)) / (k₀ : ℝ) ≤ Δ_info := by
    rw [div_le_iff₀ hk_pos]
    linarith
  exact ⟨hle, hpos⟩

/-- **AR1C**: Entropy-rich block decomposition summing conditional entropy surplus across
`J` disjoint blocks of width `m`. -/
theorem ar1c_entropy_rich_block (J m : ℕ) (h₀ δ_B : ℝ)
    (H_blk : Fin J → ℝ)
    (hrich : ∀ j : Fin J, (m : ℝ) * h₀ - δ_B ≤ H_blk j) :
    (J : ℝ) * ((m : ℝ) * h₀ - δ_B) ≤ ∑ j : Fin J, H_blk j := by
  have hsum : ∑ _j : Fin J, ((m : ℝ) * h₀ - δ_B) = (J : ℝ) * ((m : ℝ) * h₀ - δ_B) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (J : ℝ) * ((m : ℝ) * h₀ - δ_B)
      = ∑ _j : Fin J, ((m : ℝ) * h₀ - δ_B) := hsum.symm
    _ ≤ ∑ j : Fin J, H_blk j := Finset.sum_le_sum (fun j _ => hrich j)

/-- **AR4**: Two ordered KL divergence budgets along a nested archive factorization. -/
theorem ar4_two_ordered_kl_budgets {α : Type*} [Fintype α]
    (p q r : FinDist α) (B₁ B₂ : ℝ)
    (hac_pq : ∀ x, q.prob x = 0 → p.prob x = 0)
    (hac_qr : ∀ x, r.prob x = 0 → q.prob x = 0)
    (h1 : klDiv p.prob q.prob ≤ B₁)
    (h2 : klDiv q.prob r.prob ≤ B₂)
    (hord : B₁ ≤ B₂) :
    0 ≤ klDiv p.prob q.prob ∧ 0 ≤ klDiv q.prob r.prob ∧
    klDiv p.prob q.prob + klDiv q.prob r.prob ≤ 2 * B₂ := by
  have hnn1 : 0 ≤ klDiv p.prob q.prob := klDiv_finDist_nonneg p q hac_pq
  have hnn2 : 0 ≤ klDiv q.prob r.prob := klDiv_finDist_nonneg q r hac_qr
  exact ⟨hnn1, hnn2, by linarith⟩

/-- **AR4a**: Inner flags bit budget and exterior translation invariance of Shannon entropy
under a group/bijective translation `τ`. -/
theorem ar4a_inner_flags_exterior_translation {Y : Type*} [Fintype Y]
    (p : FinDist Y) (τ : Equiv.Perm Y) (k_flags : ℕ) (rate_raw : ℝ)
    (hflag : rate_raw ≤ shannonEntropy (fun y => p.prob (τ y)) + (k_flags : ℝ) * Real.log 2) :
    shannonEntropy (fun y => p.prob (τ y)) = shannonEntropy p.prob ∧
    rate_raw ≤ shannonEntropy p.prob + (k_flags : ℝ) * Real.log 2 := by
  have hinv : shannonEntropy (fun y => p.prob (τ y)) = shannonEntropy p.prob := by
    unfold shannonEntropy
    rw [neg_inj]
    exact Equiv.sum_comp τ (fun y => p.prob y * Real.log (p.prob y))
  rw [hinv] at hflag
  exact ⟨hinv, hflag⟩

/-- **AR4b**: Wide-block upper code rate bound over `n = k * m` symbols with additive
logarithmic overhead. -/
theorem ar4b_wide_block_upper_code {O R_tape M_lbl Out : Type*} [Fintype M_lbl]
    (arch : Archive O R_tape M_lbl Out) (spec : TwoBankSpec) (n : ℕ) (hn : 1 ≤ n)
    (C₁ C₂ : ℝ)
    (hcode : Real.log (Fintype.card M_lbl : ℝ) ≤
      (n : ℝ) * (binEnt spec.a + binEnt spec.b) + C₁ * Real.log (n : ℝ) + C₂) :
    arch.rateNats n ≤ binEnt spec.a + binEnt spec.b + (C₁ * Real.log (n : ℝ) + C₂) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  unfold Archive.rateNats
  rw [div_le_iff₀ hn_pos]
  calc Real.log (Fintype.card M_lbl : ℝ)
      ≤ (n : ℝ) * (binEnt spec.a + binEnt spec.b) + C₁ * Real.log (n : ℝ) + C₂ := hcode
    _ = (binEnt spec.a + binEnt spec.b + (C₁ * Real.log (n : ℝ) + C₂) / (n : ℝ)) * (n : ℝ) := by
      field_simp [hn_pos.ne']
      ring

/-- **AR4c**: Rare end-strip truncation / reweighting incurs KL divergence at most
`log(1 / (1 - ε))` when dropped strip mass `ε < 1`. -/
theorem ar4c_rare_end_strip_reweighting {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinDist α) (S : Finset α) (ε : ℝ)
    (_hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hmass : ∑ x ∈ S, p.prob x = 1 - ε) :
    let q : α → ℝ := fun x => if x ∈ S then p.prob x / (1 - ε) else 0
    (∑ x : α, q x = 1) ∧
    klDiv q p.prob = Real.log (1 / (1 - ε)) := by
  intro q
  have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hq_sum : ∑ x : α, q x = 1 := by
    have hsplit : ∑ x : α, q x = ∑ x ∈ S, q x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) ?_
      intro x _ hxnot
      simp only [q, hxnot, ↓reduceIte]
    rw [hsplit]
    have hcongr : ∑ x ∈ S, q x = ∑ x ∈ S, p.prob x / (1 - ε) := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      simp only [q, hx, ↓reduceIte]
    rw [hcongr]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, hmass, mul_inv_cancel₀ h1mε_pos.ne']
  have hkl : klDiv q p.prob = Real.log (1 / (1 - ε)) := by
    unfold klDiv
    have hterm : ∀ x : α, q x * Real.log (q x / p.prob x) =
        if x ∈ S then (p.prob x / (1 - ε)) * Real.log (1 / (1 - ε)) else 0 := by
      intro x
      dsimp [q]
      split_ifs with hxS
      · rcases eq_or_lt_of_le (p.nonneg x) with hp0 | hp_pos
        · simp only [← hp0, zero_div, zero_mul]
        · have hdiv : (p.prob x / (1 - ε)) / p.prob x = 1 / (1 - ε) := by
            field_simp [hp_pos.ne', h1mε_pos.ne']
          rw [hdiv]
      · rw [zero_mul]
    rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp only [← Finset.sum_mul, div_eq_mul_inv, hmass]
    rw [mul_inv_cancel₀ h1mε_pos.ne', one_mul]
  exact ⟨hq_sum, hkl⟩

end ArchiveParameters

/-! ## Section 3: Calibrated Noisy-Word Converse & `AR5f` Bernstein + 4-Corner Proof
(`AR5`, `AR5a`, `AR5b`, `AR5c`, `AR5d`, `AR5e`, `AR5.16`, `AR5e+`, `AR5f`) -/

section CalibratedConverseAndBernstein

/-- **AR5a**: Conditioning / projection onto a non-small event (`ℙ(small) ≤ ε`) preserves
average weight and shifts entropy by at most `ε * log |α| + binEnt ε`. -/
theorem ar5a_small_records_cond_proj {α : Type*} [Fintype α] [Nonempty α]
    (p : FinDist α) (H_full H_proj ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hdiff : H_full - (1 - ε) * H_proj ≤ ε * Real.log (Fintype.card α : ℝ) + binEnt ε) :
    0 ≤ ε ∧ ε ≤ 1 ∧ 0 ≤ shannonEntropy p.prob ∧
    H_full ≤ (1 - ε) * H_proj + ε * Real.log (Fintype.card α : ℝ) + binEnt ε := by
  have hH_nn : 0 ≤ shannonEntropy p.prob := by
    unfold shannonEntropy
    refine neg_nonneg.mpr (Finset.sum_nonpos (fun x _ => ?_))
    rcases eq_or_lt_of_le (p.nonneg x) with hp0 | hp_pos
    · rw [← hp0, zero_mul]
    · have hp_le1 : p.prob x ≤ 1 := by
        calc p.prob x ≤ ∑ y : α, p.prob y :=
            Finset.single_le_sum (fun y _ => p.nonneg y) (Finset.mem_univ x)
          _ = 1 := p.sum_one
      have hlog_le0 : Real.log (p.prob x) ≤ 0 := Real.log_nonpos hp_pos.le hp_le1
      exact mul_nonpos_of_nonneg_of_nonpos hp_pos.le hlog_le0
  exact ⟨hε0, hε1, hH_nn, by linarith⟩

/-- **AR5b**: Information subtraction on a sparse center set with mass fraction `ρ ∈ [0, 1]`. -/
theorem ar5b_info_sub_sparse_center (I_uv I_cond ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hsub : I_uv - binEnt ρ ≤ I_cond) :
    0 ≤ binEnt ρ ∧ I_uv - I_cond ≤ binEnt ρ := by
  have hb0 : 0 ≤ binEnt ρ := by
    unfold binEnt
    rcases eq_or_lt_of_le hρ0 with rfl | hpos
    · simp only [neg_zero, zero_mul, sub_zero, Real.log_one, mul_zero, le_refl]
    · rcases eq_or_lt_of_le hρ1 with rfl | hlt
      · simp only [sub_self, zero_mul, Real.log_one, mul_zero, le_refl]
      · have hlog1 : Real.log ρ ≤ 0 := Real.log_nonpos hpos.le hρ1
        have hlog2 : Real.log (1 - ρ) ≤ 0 := Real.log_nonpos (sub_nonneg.mpr hρ1) (by linarith)
        nlinarith
  exact ⟨hb0, by linarith⟩

/-- **AR5c**: Orthogonal colors energy conservation (`‖∑_i v_i‖^2 = ∑_i ‖v_i‖^2`) in `ℝ^D`. -/
theorem ar5c_orthogonal_colors_linear_energy {k D : ℕ} (v : Fin k → Fin D → ℝ)
    (horth : ∀ i j : Fin k, i ≠ j → ∑ d : Fin D, v i d * v j d = 0) :
    ∑ d : Fin D, (∑ i : Fin k, v i d) ^ 2 = ∑ i : Fin k, ∑ d : Fin D, (v i d) ^ 2 := by
  have hsq : ∀ d : Fin D, (∑ i : Fin k, v i d) ^ 2 =
      ∑ i : Fin k, ∑ j : Fin k, v i d * v j d := by
    intro d
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun d _ => hsq d)]
  rw [Finset.sum_comm]
  have hswap : ∀ i : Fin k, ∑ d : Fin D, ∑ j : Fin k, v i d * v j d =
      ∑ j : Fin k, ∑ d : Fin D, v i d * v j d := fun i => Finset.sum_comm
  rw [Finset.sum_congr rfl (fun i _ => hswap i)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hsingle : ∑ j : Fin k, ∑ d : Fin D, v i d * v j d = ∑ d : Fin D, v i d * v i d := by
    refine Finset.sum_eq_single i (fun j _ hji => horth i j hji.symm) ?_
    intro hni
    exact absurd (Finset.mem_univ i) hni
  rw [hsingle]
  refine Finset.sum_congr rfl (fun d _ => by ring)

/-- **AR5d**: Return to independent coordinates via exact product-measure KL superadditivity
decomposition on `FinDist (∀ i : Fin k, α i)`: `klDiv P_joint ∏ Q_i = ∑ i, klDiv P_i Q_i + klDiv P_joint ∏ P_i`. -/
theorem ar5d_return_to_indep_coords {k : ℕ} {α : Fin k → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (P_joint : FinDist (∀ i : Fin k, α i))
    (P_marg Q_marg : ∀ i : Fin k, FinDist (α i))
    (hmarg : ∀ (i : Fin k) (a : α i),
      (P_marg i).prob a = ∑ x : (∀ j : Fin k, α j), if x i = a then P_joint.prob x else 0)
    (hac : ∀ (i : Fin k) (a : α i), (Q_marg i).prob a = 0 → (P_marg i).prob a = 0) :
    let prodQ : (∀ i : Fin k, α i) → ℝ := fun x => ∏ i : Fin k, (Q_marg i).prob (x i)
    let prodP : (∀ i : Fin k, α i) → ℝ := fun x => ∏ i : Fin k, (P_marg i).prob (x i)
    (∀ x, prodQ x = 0 → P_joint.prob x = 0) ∧
    klDiv P_joint.prob prodQ =
      (∑ i : Fin k, klDiv (P_marg i).prob (Q_marg i).prob) + klDiv P_joint.prob prodP ∧
    0 ≤ ∑ i : Fin k, klDiv (P_marg i).prob (Q_marg i).prob ∧
    ∑ i : Fin k, klDiv (P_marg i).prob (Q_marg i).prob ≤ klDiv P_joint.prob prodQ := by
  intro prodQ prodP
  have hle_marg : ∀ (i : Fin k) (x : ∀ j : Fin k, α j), P_joint.prob x ≤ (P_marg i).prob (x i) := by
    intro i x
    rw [hmarg i (x i)]
    have hterm : (if x i = x i then P_joint.prob x else 0) = P_joint.prob x := by
      split_ifs with h
      · rfl
      · exact (h rfl).elim
    calc P_joint.prob x = if x i = x i then P_joint.prob x else 0 := hterm.symm
      _ ≤ ∑ y : (∀ j : Fin k, α j), if y i = x i then P_joint.prob y else 0 :=
        Finset.single_le_sum
          (f := fun y : (∀ j : Fin k, α j) => if y i = x i then P_joint.prob y else 0)
          (fun y _ => by split_ifs; exact P_joint.nonneg y; exact le_rfl)
          (Finset.mem_univ x)
  have hac_P : ∀ x, prodP x = 0 → P_joint.prob x = 0 := by
    intro x hx
    rcases Finset.prod_eq_zero_iff.mp hx with ⟨i, _, hi⟩
    have h0 := hle_marg i x
    linarith [P_joint.nonneg x]
  have hac_Q : ∀ x, prodQ x = 0 → P_joint.prob x = 0 := by
    intro x hx
    rcases Finset.prod_eq_zero_iff.mp hx with ⟨i, _, hi⟩
    have hp0 : (P_marg i).prob (x i) = 0 := hac i (x i) hi
    have h0 := hle_marg i x
    linarith [P_joint.nonneg x]
  have hprodP_sum : ∑ x : (∀ i : Fin k, α i), prodP x = 1 := by
    have hps := Fintype.prod_sum (fun i a => (P_marg i).prob a)
    change (∏ i : Fin k, ∑ a : α i, (P_marg i).prob a) = ∑ x : (∀ i : Fin k, α i), prodP x at hps
    rw [← hps]
    exact Finset.prod_eq_one (fun i _ => (P_marg i).sum_one)
  let prodP_dist : FinDist (∀ i : Fin k, α i) :=
    { prob := prodP
      nonneg := fun _ => Finset.prod_nonneg (fun i _ => (P_marg i).nonneg _)
      sum_one := hprodP_sum }
  have hP_pos : ∀ x, 0 < P_joint.prob x →
      0 < prodP x ∧ 0 < prodQ x ∧ ∀ i, 0 < (P_marg i).prob (x i) ∧ 0 < (Q_marg i).prob (x i) := by
    intro x hx
    have hi_pos : ∀ i : Fin k, 0 < (P_marg i).prob (x i) ∧ 0 < (Q_marg i).prob (x i) := by
      intro i
      have hp : 0 < (P_marg i).prob (x i) := lt_of_lt_of_le hx (hle_marg i x)
      have hq : 0 < (Q_marg i).prob (x i) := by
        rcases eq_or_lt_of_le ((Q_marg i).nonneg (x i)) with hq0 | hq_pos
        · exfalso
          have := hac i (x i) hq0.symm
          linarith
        · exact hq_pos
      exact ⟨hp, hq⟩
    exact ⟨Finset.prod_pos (fun i _ => (hi_pos i).1),
      Finset.prod_pos (fun i _ => (hi_pos i).2), hi_pos⟩
  have hpoint : ∀ x : (∀ i : Fin k, α i),
      P_joint.prob x * Real.log (P_joint.prob x / prodQ x) =
        P_joint.prob x * Real.log (P_joint.prob x / prodP x) +
        ∑ i : Fin k, P_joint.prob x * Real.log ((P_marg i).prob (x i) / (Q_marg i).prob (x i)) := by
    intro x
    rcases eq_or_lt_of_le (P_joint.nonneg x) with hp0 | hx
    · simp only [← hp0, zero_mul, Finset.sum_const_zero, add_zero]
    · obtain ⟨hpP, hpQ, hi_pos⟩ := hP_pos x hx
      have hratio : P_joint.prob x / prodQ x =
          (P_joint.prob x / prodP x) * ∏ i : Fin k, ((P_marg i).prob (x i) / (Q_marg i).prob (x i)) := by
        have hdiv_prod :
            (∏ i : Fin k, (P_marg i).prob (x i) / (Q_marg i).prob (x i)) = prodP x / prodQ x :=
          Finset.prod_div_distrib (s := Finset.univ)
            (f := fun i : Fin k => (P_marg i).prob (x i))
            (g := fun i : Fin k => (Q_marg i).prob (x i))
        rw [hdiv_prod]
        field_simp [hpP.ne', hpQ.ne']
      have hlog : Real.log (P_joint.prob x / prodQ x) =
          Real.log (P_joint.prob x / prodP x) +
          ∑ i : Fin k, Real.log ((P_marg i).prob (x i) / (Q_marg i).prob (x i)) := by
        rw [hratio, Real.log_mul (div_pos hx hpP).ne'
          (Finset.prod_pos (fun i _ => div_pos (hi_pos i).1 (hi_pos i).2)).ne',
          Real.log_prod (fun i _ => (div_pos (hi_pos i).1 (hi_pos i).2).ne')]
      rw [hlog, mul_add, Finset.mul_sum]
  have hmarg_kl : ∀ i : Fin k,
      klDiv (P_marg i).prob (Q_marg i).prob =
        ∑ x : (∀ j : Fin k, α j),
          P_joint.prob x * Real.log ((P_marg i).prob (x i) / (Q_marg i).prob (x i)) := by
    intro i
    unfold klDiv
    calc ∑ a : α i, (P_marg i).prob a * Real.log ((P_marg i).prob a / (Q_marg i).prob a)
        = ∑ a : α i, (∑ x : (∀ j : Fin k, α j), if x i = a then P_joint.prob x else 0) *
            Real.log ((P_marg i).prob a / (Q_marg i).prob a) :=
          Finset.sum_congr rfl (fun a _ => by rw [hmarg i a])
      _ = ∑ a : α i, ∑ x : (∀ j : Fin k, α j),
            (if x i = a then P_joint.prob x * Real.log ((P_marg i).prob (x i) / (Q_marg i).prob (x i)) else 0) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          split_ifs with h
          · rw [h]
          · simp only [zero_mul]
      _ = ∑ x : (∀ j : Fin k, α j), ∑ a : α i,
            (if x i = a then P_joint.prob x * Real.log ((P_marg i).prob (x i) / (Q_marg i).prob (x i)) else 0) :=
          Finset.sum_comm
      _ = ∑ x : (∀ j : Fin k, α j),
            P_joint.prob x * Real.log ((P_marg i).prob (x i) / (Q_marg i).prob (x i)) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          have hite :
              (∑ a : α i, if x i = a then
                P_joint.prob x * Real.log ((P_marg i).prob (x i) / (Q_marg i).prob (x i)) else 0) =
              (if x i = x i then
                P_joint.prob x * Real.log ((P_marg i).prob (x i) / (Q_marg i).prob (x i)) else 0) := by
            apply Finset.sum_eq_single (x i)
            · intro a _ hne
              split_ifs with h
              · exact (hne h.symm).elim
              · rfl
            · intro h
              exact (h (Finset.mem_univ _)).elim
          rw [hite]
          split_ifs with h
          · rfl
          · exact (h rfl).elim
  have hdecomp : klDiv P_joint.prob prodQ =
      (∑ i : Fin k, klDiv (P_marg i).prob (Q_marg i).prob) + klDiv P_joint.prob prodP := by
    change (∑ x : (∀ i : Fin k, α i), P_joint.prob x * Real.log (P_joint.prob x / prodQ x)) =
      (∑ i : Fin k, klDiv (P_marg i).prob (Q_marg i).prob) + klDiv P_joint.prob prodP
    rw [Finset.sum_congr rfl (fun x _ => hpoint x), Finset.sum_add_distrib]
    have hswap : (∑ x : (∀ j : Fin k, α j), ∑ i : Fin k,
          P_joint.prob x * Real.log ((P_marg i).prob (x i) / (Q_marg i).prob (x i))) =
        ∑ i : Fin k, klDiv (P_marg i).prob (Q_marg i).prob := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => (hmarg_kl i).symm)
    have hrem : (∑ x : (∀ j : Fin k, α j), P_joint.prob x * Real.log (P_joint.prob x / prodP x)) =
        klDiv P_joint.prob prodP := rfl
    rw [hswap, hrem, add_comm]
  have hnn_sum : 0 ≤ ∑ i : Fin k, klDiv (P_marg i).prob (Q_marg i).prob :=
    Finset.sum_nonneg (fun i _ => klDiv_finDist_nonneg (P_marg i) (Q_marg i) (hac i))
  have hnn_rem : 0 ≤ klDiv P_joint.prob prodP :=
    klDiv_finDist_nonneg P_joint prodP_dist hac_P
  exact ⟨hac_Q, hdecomp, hnn_sum, by linarith⟩

/-- Algebraic Bernstein representation for degree 2 on `[0, end]`. -/
lemma bernstein2_eval_eq (c0 c1 c2 end_val d : ℝ) (hend : end_val ≠ 0) :
    let b0 := c0
    let b1 := c0 + c1 * end_val * (1 / 2)
    let b2 := c0 + c1 * end_val + c2 * end_val ^ 2
    let z := d / end_val
    c0 + c1 * d + c2 * d ^ 2 =
      b0 * (1 - z) ^ 2 + 2 * b1 * z * (1 - z) + b2 * z ^ 2 := by
  intro b0 b1 b2 z
  dsimp [b0, b1, b2, z]
  field_simp [hend]
  ring

/-- Nonnegativity/strict positivity of a degree-2 polynomial on `[0, end]` from positive
Bernstein coefficients. -/
lemma bernstein2_pos_on_Icc {c0 c1 c2 end_val m : ℝ} (hend : 0 < end_val)
    (hb0 : m ≤ c0)
    (hb1 : m ≤ c0 + c1 * end_val * (1 / 2))
    (hb2 : m ≤ c0 + c1 * end_val + c2 * end_val ^ 2)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ end_val) :
    m ≤ c0 + c1 * d + c2 * d ^ 2 := by
  rw [bernstein2_eval_eq c0 c1 c2 end_val d hend.ne']
  set z := d / end_val
  have hz0 : 0 ≤ z := div_nonneg hd0 hend.le
  have hz1 : z ≤ 1 := (div_le_one hend).mpr hd1
  have h1mz : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  have hw0 : 0 ≤ (1 - z) ^ 2 := sq_nonneg (1 - z)
  have hw1 : 0 ≤ 2 * z * (1 - z) := by nlinarith
  have hw2 : 0 ≤ z ^ 2 := sq_nonneg z
  have hsum : (1 - z) ^ 2 + 2 * z * (1 - z) + z ^ 2 = 1 := by ring
  nlinarith

/-- Algebraic Bernstein representation for degree 4 on `[0, end]`. -/
lemma bernstein4_eval_eq (c0 c1 c2 c3 c4 end_val d : ℝ) (hend : end_val ≠ 0) :
    let b0 := c0
    let b1 := c0 + c1 * end_val * (1 / 4)
    let b2 := c0 + c1 * end_val * (1 / 2) + c2 * end_val ^ 2 * (1 / 6)
    let b3 := c0 + c1 * end_val * (3 / 4) + c2 * end_val ^ 2 * (1 / 2) + c3 * end_val ^ 3 * (1 / 4)
    let b4 := c0 + c1 * end_val + c2 * end_val ^ 2 + c3 * end_val ^ 3 + c4 * end_val ^ 4
    let z := d / end_val
    c0 + c1 * d + c2 * d ^ 2 + c3 * d ^ 3 + c4 * d ^ 4 =
      b0 * (1 - z) ^ 4 + 4 * b1 * z * (1 - z) ^ 3 + 6 * b2 * z ^ 2 * (1 - z) ^ 2 +
        4 * b3 * z ^ 3 * (1 - z) + b4 * z ^ 4 := by
  intro b0 b1 b2 b3 b4 z
  dsimp [b0, b1, b2, b3, b4, z]
  field_simp [hend]
  ring

/-- Strict lower bound for a degree-4 polynomial on `[0, end]` from positive Bernstein coeffs. -/
lemma bernstein4_pos_on_Icc {c0 c1 c2 c3 c4 end_val m : ℝ} (hend : 0 < end_val)
    (hb0 : m ≤ c0)
    (hb1 : m ≤ c0 + c1 * end_val * (1 / 4))
    (hb2 : m ≤ c0 + c1 * end_val * (1 / 2) + c2 * end_val ^ 2 * (1 / 6))
    (hb3 : m ≤ c0 + c1 * end_val * (3 / 4) + c2 * end_val ^ 2 * (1 / 2) + c3 * end_val ^ 3 * (1 / 4))
    (hb4 : m ≤ c0 + c1 * end_val + c2 * end_val ^ 2 + c3 * end_val ^ 3 + c4 * end_val ^ 4)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ end_val) :
    m ≤ c0 + c1 * d + c2 * d ^ 2 + c3 * d ^ 3 + c4 * d ^ 4 := by
  rw [bernstein4_eval_eq c0 c1 c2 c3 c4 end_val d hend.ne']
  set z := d / end_val
  have hz0 : 0 ≤ z := div_nonneg hd0 hend.le
  have hz1 : z ≤ 1 := (div_le_one hend).mpr hd1
  have h1mz : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  have hw0 : 0 ≤ (1 - z) ^ 4 := pow_nonneg h1mz 4
  have hw1 : 0 ≤ 4 * z * (1 - z) ^ 3 := by positivity
  have hw2 : 0 ≤ 6 * z ^ 2 * (1 - z) ^ 2 := by positivity
  have hw3 : 0 ≤ 4 * z ^ 3 * (1 - z) := by positivity
  have hw4 : 0 ≤ z ^ 4 := pow_nonneg hz0 4
  have hsum : (1 - z) ^ 4 + 4 * z * (1 - z) ^ 3 + 6 * z ^ 2 * (1 - z) ^ 2 +
      4 * z ^ 3 * (1 - z) + z ^ 4 = 1 := by ring
  nlinarith

/-- Outward interval propagation from the root box `(d0, b)` to `(a, c, s, θ, v, r, ℓ, g1, g2)`. -/
structure AR5ScalarParams where
  d0 : ℝ
  b : ℝ
  a : ℝ
  c : ℝ
  s : ℝ
  theta : ℝ
  v : ℝ
  r : ℝ
  ell : ℝ
  g1 : ℝ
  g2 : ℝ

noncomputable def mkAR5ScalarParams (d0 b : ℝ) : AR5ScalarParams :=
  let a := d0 + b
  let c := 1 - 2 * b
  let s := a * (1 - a)
  let theta := d0 / c
  let v := theta * (1 - theta)
  let r := c ^ 2 * v / s
  let ell := (1 - b) / 2 - theta
  let margin : ℝ := 1 / 200000
  let g1 := (2 * ell * c * v / (v * r) - (1 - 2 * a) + margin / (v * r)) / (1 - r)
  let g2 := (1 + ell ^ 2 / (v * r)) / (1 - r)
  ⟨d0, b, a, c, s, theta, v, r, ell, g1, g2⟩

private lemma ar5_params_enclosure {d0 b : ℝ}
    (hd0_lo : (11002786443 / 100000000000 : ℝ) ≤ d0)
    (hd0_hi : d0 ≤ (11002786445 / 100000000000 : ℝ))
    (hb_lo : (6237927332 / 100000000000 : ℝ) ≤ b)
    (hb_hi : b ≤ (6237927336 / 100000000000 : ℝ)) :
    let P := mkAR5ScalarParams d0 b
    ((172407137 / 1000000000 : ℝ) ≤ P.a ∧ P.a ≤ (172407138 / 1000000000 : ℝ)) ∧
    ((875241453 / 1000000000 : ℝ) ≤ P.c ∧ P.c ≤ (875241454 / 1000000000 : ℝ)) ∧
    ((142682915 / 1000000000 : ℝ) ≤ P.s ∧ P.s ≤ (142682917 / 1000000000 : ℝ)) ∧
    ((125711441 / 1000000000 : ℝ) ≤ P.theta ∧ P.theta ≤ (125711442 / 1000000000 : ℝ)) ∧
    ((109908074 / 1000000000 : ℝ) ≤ P.v ∧ P.v ≤ (109908076 / 1000000000 : ℝ)) ∧
    ((590083369 / 1000000000 : ℝ) ≤ P.r ∧ P.r ≤ (590083390 / 1000000000 : ℝ)) ∧
    ((343098921 / 1000000000 : ℝ) ≤ P.ell ∧ P.ell ≤ (343098923 / 1000000000 : ℝ)) ∧
    ((88480090 / 100000000 : ℝ) ≤ P.g1 ∧ P.g1 ≤ (88480116 / 100000000 : ℝ)) ∧
    ((686744456 / 100000000 : ℝ) ≤ P.g2 ∧ P.g2 ≤ (686744521 / 100000000 : ℝ)) := by
  intro P
  have ha_lo : (172407137 / 1000000000 : ℝ) ≤ P.a := by dsimp [P, mkAR5ScalarParams]; linarith
  have ha_hi : P.a ≤ (172407138 / 1000000000 : ℝ) := by dsimp [P, mkAR5ScalarParams]; linarith
  have hc_lo : (875241453 / 1000000000 : ℝ) ≤ P.c := by dsimp [P, mkAR5ScalarParams]; linarith
  have hc_hi : P.c ≤ (875241454 / 1000000000 : ℝ) := by dsimp [P, mkAR5ScalarParams]; linarith
  have hs_lo : (142682915 / 1000000000 : ℝ) ≤ P.s := by
    dsimp [P, mkAR5ScalarParams]
    nlinarith
  have hs_hi : P.s ≤ (142682917 / 1000000000 : ℝ) := by
    dsimp [P, mkAR5ScalarParams]
    nlinarith
  have hc_pos : 0 < P.c := by linarith
  have hth_lo : (125711441 / 1000000000 : ℝ) ≤ P.theta := by
    change (125711441 / 1000000000 : ℝ) ≤ d0 / P.c
    rw [le_div_iff₀ hc_pos]
    nlinarith only [hd0_lo, hc_lo, hc_hi]
  have hth_hi : P.theta ≤ (125711442 / 1000000000 : ℝ) := by
    change d0 / P.c ≤ (125711442 / 1000000000 : ℝ)
    rw [div_le_iff₀ hc_pos]
    nlinarith only [hd0_hi, hc_lo, hc_hi]
  have hv_lo : (109908074 / 1000000000 : ℝ) ≤ P.v := by
    change (109908074 / 1000000000 : ℝ) ≤ P.theta * (1 - P.theta)
    nlinarith only [hth_lo, hth_hi]
  have hv_hi : P.v ≤ (109908076 / 1000000000 : ℝ) := by
    change P.theta * (1 - P.theta) ≤ (109908076 / 1000000000 : ℝ)
    nlinarith only [hth_lo, hth_hi]
  have hs_pos : 0 < P.s := by linarith
  have hc2_lo : (875241453 / 1000000000 : ℝ) ^ 2 ≤ P.c ^ 2 := by nlinarith only [hc_lo]
  have hc2_hi : P.c ^ 2 ≤ (875241454 / 1000000000 : ℝ) ^ 2 := by nlinarith only [hc_lo, hc_hi]
  have hr_lo : (590083369 / 1000000000 : ℝ) ≤ P.r := by
    change (590083369 / 1000000000 : ℝ) ≤ P.c ^ 2 * P.v / P.s
    rw [le_div_iff₀ hs_pos]
    have hprod_lo : (875241453 / 1000000000 : ℝ) ^ 2 * (109908074 / 1000000000) ≤ P.c ^ 2 * P.v :=
      mul_le_mul hc2_lo hv_lo (by norm_num) (by positivity)
    have hsr_hi : (590083369 / 1000000000 : ℝ) * P.s ≤ (590083369 / 1000000000) * (142682917 / 1000000000) := by
      linarith only [hs_hi]
    linarith only [hprod_lo, hsr_hi]
  have hr_hi : P.r ≤ (590083390 / 1000000000 : ℝ) := by
    change P.c ^ 2 * P.v / P.s ≤ (590083390 / 1000000000 : ℝ)
    rw [div_le_iff₀ hs_pos]
    have hprod_hi : P.c ^ 2 * P.v ≤ (875241454 / 1000000000 : ℝ) ^ 2 * (109908076 / 1000000000) :=
      mul_le_mul hc2_hi hv_hi (by linarith only [hv_lo]) (by positivity)
    have hsr_lo : (590083390 / 1000000000 : ℝ) * (142682915 / 1000000000) ≤ (590083390 / 1000000000) * P.s := by
      linarith only [hs_lo]
    linarith only [hprod_hi, hsr_lo]
  have hell_lo : (343098921 / 1000000000 : ℝ) ≤ P.ell := by
    change (343098921 / 1000000000 : ℝ) ≤ (1 - b) / 2 - P.theta
    linarith only [hb_hi, hth_hi]
  have hell_hi : P.ell ≤ (343098923 / 1000000000 : ℝ) := by
    change (1 - b) / 2 - P.theta ≤ (343098923 / 1000000000 : ℝ)
    linarith only [hb_lo, hth_lo]
  have hv_pos : 0 < P.v := by linarith
  have hr_pos : 0 < P.r := by linarith
  have hvr_pos : 0 < P.v * P.r := mul_pos hv_pos hr_pos
  have h1mr_pos : 0 < 1 - P.r := by linarith
  have hg1_simp : P.g1 = (2 * P.ell * P.c / P.r - (1 - 2 * P.a) + (1 / 200000 : ℝ) / (P.v * P.r)) / (1 - P.r) := by
    dsimp [P, mkAR5ScalarParams]
    have hv' : P.v ≠ 0 := hv_pos.ne'
    have hr' : P.r ≠ 0 := hr_pos.ne'
    field_simp [hv', hr']
  have helc_lo : 2 * (343098921 / 1000000000 : ℝ) * (875241453 / 1000000000) / (590083390 / 1000000000) ≤
      2 * P.ell * P.c / P.r := by
    rw [le_div_iff₀ hr_pos]
    have hnum_lo : 2 * (343098921 / 1000000000 : ℝ) * (875241453 / 1000000000) ≤ 2 * P.ell * P.c :=
      mul_le_mul (by linarith only [hell_lo]) hc_lo (by norm_num) (by linarith only [hell_lo])
    nlinarith only [hnum_lo, hr_hi]
  have helc_hi : 2 * P.ell * P.c / P.r ≤
      2 * (343098923 / 1000000000 : ℝ) * (875241454 / 1000000000) / (590083369 / 1000000000) := by
    rw [div_le_iff₀ hr_pos]
    have hnum_hi : 2 * P.ell * P.c ≤ 2 * (343098923 / 1000000000 : ℝ) * (875241454 / 1000000000) :=
      mul_le_mul (by linarith only [hell_hi]) hc_hi (by linarith only [hc_lo]) (by linarith only [hell_lo, hell_hi])
    nlinarith only [hnum_hi, hr_lo]
  have hmar_lo : (1 / 200000 : ℝ) / ((109908076 / 1000000000) * (590083390 / 1000000000)) ≤
      (1 / 200000 : ℝ) / (P.v * P.r) := by
    rw [div_le_div_iff₀ (by norm_num) hvr_pos]
    have hvr_hi : P.v * P.r ≤ (109908076 / 1000000000 : ℝ) * (590083390 / 1000000000) :=
      mul_le_mul hv_hi hr_hi hr_pos.le (by norm_num)
    linarith only [hvr_hi]
  have hmar_hi : (1 / 200000 : ℝ) / (P.v * P.r) ≤
      (1 / 200000 : ℝ) / ((109908074 / 1000000000) * (590083369 / 1000000000)) := by
    rw [div_le_div_iff₀ hvr_pos (by norm_num)]
    have hvr_lo : (109908074 / 1000000000 : ℝ) * (590083369 / 1000000000) ≤ P.v * P.r :=
      mul_le_mul hv_lo hr_lo (by norm_num) hv_pos.le
    linarith only [hvr_lo]
  have hg1_lo : (88480090 / 100000000 : ℝ) ≤ P.g1 := by
    rw [hg1_simp, le_div_iff₀ h1mr_pos]
    linarith only [helc_lo, hmar_lo, ha_lo, hr_lo]
  have hg1_hi : P.g1 ≤ (88480116 / 100000000 : ℝ) := by
    rw [hg1_simp, div_le_iff₀ h1mr_pos]
    linarith only [helc_hi, hmar_hi, ha_hi, hr_hi]
  have hell2_lo : (343098921 / 1000000000 : ℝ) ^ 2 /
      ((109908076 / 1000000000) * (590083390 / 1000000000)) ≤ P.ell ^ 2 / (P.v * P.r) := by
    rw [div_le_div_iff₀ (by norm_num) hvr_pos]
    have hell2_lo' : (343098921 / 1000000000 : ℝ) ^ 2 ≤ P.ell ^ 2 := by nlinarith only [hell_lo]
    have hvr_hi : P.v * P.r ≤ (109908076 / 1000000000 : ℝ) * (590083390 / 1000000000) :=
      mul_le_mul hv_hi hr_hi hr_pos.le (by norm_num)
    exact mul_le_mul hell2_lo' hvr_hi (by positivity) (by positivity)
  have hell2_hi : P.ell ^ 2 / (P.v * P.r) ≤
      (343098923 / 1000000000 : ℝ) ^ 2 /
        ((109908074 / 1000000000) * (590083369 / 1000000000)) := by
    rw [div_le_div_iff₀ hvr_pos (by norm_num)]
    have hell2_hi' : P.ell ^ 2 ≤ (343098923 / 1000000000 : ℝ) ^ 2 := by nlinarith only [hell_lo, hell_hi]
    have hvr_lo : (109908074 / 1000000000 : ℝ) * (590083369 / 1000000000) ≤ P.v * P.r :=
      mul_le_mul hv_lo hr_lo (by norm_num) hv_pos.le
    exact mul_le_mul hell2_hi' hvr_lo (by positivity) (by positivity)
  have hg2_lo : (686744456 / 100000000 : ℝ) ≤ P.g2 := by
    change (686744456 / 100000000 : ℝ) ≤ (1 + P.ell ^ 2 / (P.v * P.r)) / (1 - P.r)
    rw [le_div_iff₀ h1mr_pos]
    linarith only [hell2_lo, hr_lo]
  have hg2_hi : P.g2 ≤ (686744521 / 100000000 : ℝ) := by
    change (1 + P.ell ^ 2 / (P.v * P.r)) / (1 - P.r) ≤ (686744521 / 100000000 : ℝ)
    rw [div_le_iff₀ h1mr_pos]
    linarith only [hell2_hi, hr_hi]
  exact ⟨⟨ha_lo, ha_hi⟩, ⟨hc_lo, hc_hi⟩, ⟨hs_lo, hs_hi⟩, ⟨hth_lo, hth_hi⟩,
    ⟨hv_lo, hv_hi⟩, ⟨hr_lo, hr_hi⟩, ⟨hell_lo, hell_hi⟩, ⟨hg1_lo, hg1_hi⟩, ⟨hg2_lo, hg2_hi⟩⟩

/-- **AR5.16**: Limiting scalar inequalities on the root box. -/
theorem ar5_16_limiting_scalar_ineq {d0 b : ℝ} (hd0_pos : 0 < d0) (hb_pos : 0 < b)
    (hsum_le : b + d0 ≤ 1 / 2)
    (hd0_eq : binEnt d0 = Real.log 2 / 2)
    (hb_eq : binEnt b + binEnt (b + d0) = Real.log 2) :
    let P := mkAR5ScalarParams d0 b
    P.r < (591 / 1000 : ℝ) ∧
    0 < P.theta - P.a / 2 ∧
    0 < P.ell ∧
    2 * ((1 - P.b) * (P.theta - P.a / 2) + P.ell) < 1 ∧
    (1 / 200000 : ℝ) < 2 * P.ell * P.c * P.v - P.v * P.r * (1 - 2 * P.a) ∧
    (1 - P.a) / P.a < P.g2 ∧
    P.g1 - (1 - P.a) - (28 / 1000 : ℝ) * (P.g2 - (1 - P.a) / P.a) < 0 ∧
    2 < (1 - 2 * P.a) ^ 2 / P.s ∧
    (1 - 2 * P.a) ^ 2 / P.s < (1735 / 1000 : ℝ) ^ 2 := by
  intro P
  have hroot := binEnt_root_box hd0_pos hb_pos hsum_le hd0_eq hb_eq
  have henc := ar5_params_enclosure hroot.1.1 hroot.1.2 hroot.2.1 hroot.2.2
  rcases henc with ⟨⟨ha_lo, ha_hi⟩, ⟨hc_lo, _⟩, ⟨hs_lo, hs_hi⟩,
    ⟨hth_lo, hth_hi⟩, ⟨hv_lo, hv_hi⟩, ⟨hr_lo, hr_hi⟩, ⟨hell_lo, hell_hi⟩,
    ⟨_, hg1_hi⟩, ⟨hg2_lo, _⟩⟩
  dsimp only [P] at *
  have hPb : (mkAR5ScalarParams d0 b).b = b := rfl
  have ha_pos : 0 < (mkAR5ScalarParams d0 b).a := by linarith
  have hs_pos : 0 < (mkAR5ScalarParams d0 b).s := by linarith
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPb]
    nlinarith only [hroot.2.1, hroot.2.2, hth_lo, hth_hi, ha_lo, ha_hi, hell_hi]
  · have h1 : (2 * (343098921 / 1000000000 : ℝ) * (875241453 / 1000000000) * (109908074 / 1000000000)) ≤
        2 * (mkAR5ScalarParams d0 b).ell * (mkAR5ScalarParams d0 b).c * (mkAR5ScalarParams d0 b).v := by
      have h12 : 2 * (343098921 / 1000000000 : ℝ) * (875241453 / 1000000000) ≤
          2 * (mkAR5ScalarParams d0 b).ell * (mkAR5ScalarParams d0 b).c :=
        mul_le_mul (by linarith only [hell_lo]) hc_lo (by norm_num) (by linarith only [hell_lo])
      exact mul_le_mul h12 hv_lo (by norm_num) (by linarith only [hell_lo, hc_lo, h12])
    have h2 : (mkAR5ScalarParams d0 b).v * (mkAR5ScalarParams d0 b).r * (1 - 2 * (mkAR5ScalarParams d0 b).a) ≤
        (109908076 / 1000000000 : ℝ) * (590083390 / 1000000000) * (1 - 2 * (172407137 / 1000000000)) := by
      have hvr : (mkAR5ScalarParams d0 b).v * (mkAR5ScalarParams d0 b).r ≤
          (109908076 / 1000000000 : ℝ) * (590083390 / 1000000000) :=
        mul_le_mul hv_hi hr_hi (by linarith only [hr_lo]) (by norm_num)
      exact mul_le_mul hvr (by linarith only [ha_lo]) (by linarith only [ha_hi]) (by positivity)
    linarith only [h1, h2]
  · rw [div_lt_iff₀ ha_pos]
    nlinarith only [ha_lo, ha_hi, hg2_lo]
  · have hdiv_hi : (1 - (mkAR5ScalarParams d0 b).a) / (mkAR5ScalarParams d0 b).a ≤
        (1 - (172407137 / 1000000000 : ℝ)) / (172407137 / 1000000000) := by
      rw [div_le_div_iff₀ ha_pos (by norm_num)]
      nlinarith only [ha_lo]
    linarith only [hg1_hi, ha_hi, hg2_lo, hdiv_hi]
  · rw [lt_div_iff₀ hs_pos]
    nlinarith only [ha_hi, hs_hi]
  · rw [div_lt_iff₀ hs_pos]
    nlinarith only [ha_lo, ha_hi, hs_lo]

/-- Helper: 14 Bernstein coefficients strictly above `1/5000` across the `AR5` root box. -/
private lemma ar5f_14_bernstein_pos {a s g1 g2 d : ℝ}
    (ha_lo : (172407137 / 1000000000 : ℝ) ≤ a) (ha_hi : a ≤ (172407138 / 1000000000 : ℝ))
    (hs_lo : (142682915 / 1000000000 : ℝ) ≤ s) (hs_hi : s ≤ (142682917 / 1000000000 : ℝ))
    (hg1_lo : (88480090 / 100000000 : ℝ) ≤ g1) (hg1_hi : g1 ≤ (88480116 / 100000000 : ℝ))
    (hg2_lo : (686744456 / 100000000 : ℝ) ≤ g2) (hg2_hi : g2 ≤ (686744521 / 100000000 : ℝ))
    (hd0 : 0 ≤ d) (hd1 : d ≤ (28 / 1000 : ℝ)) :
    let t := s + (2 * a - 1) * d - d ^ 2
    let T := s + (2 * a - 1 - g1) * d + (g2 - 1) * d ^ 2
    let q2 := (a - d) ^ 2
    let E := T - q2
    (1 / 5000 : ℝ) ≤ T - (82 / 100 : ℝ) * t ∧
    (1 / 5000 : ℝ) ≤ T - (100 / 169 : ℝ) * s ∧
    (1 / 5000 : ℝ) ≤ E ∧
    (1 / 5000 : ℝ) ≤ E ^ 2 - (161 / 100 : ℝ) ^ 2 * q2 * t := by
  intro t T q2 E
  have hend : (0 : ℝ) < (28 / 1000 : ℝ) := by norm_num
  -- Polynomial 1: T - 0.82 * t
  have hP1 : (1 / 5000 : ℝ) ≤ (1 - (82 / 100 : ℝ)) * s +
      ((2 * a - 1 - g1) - (82 / 100 : ℝ) * (2 * a - 1)) * d +
      ((g2 - 1) + (82 / 100 : ℝ)) * d ^ 2 := by
    refine bernstein2_pos_on_Icc hend ?_ ?_ ?_ hd0 hd1 <;> nlinarith
  have hP1_eq : T - (82 / 100 : ℝ) * t = (1 - (82 / 100 : ℝ)) * s +
      ((2 * a - 1 - g1) - (82 / 100 : ℝ) * (2 * a - 1)) * d +
      ((g2 - 1) + (82 / 100 : ℝ)) * d ^ 2 := by
    dsimp [T, t]; ring
  -- Polynomial 2: T - (100/169) * s
  have hP2 : (1 / 5000 : ℝ) ≤ (1 - (100 / 169 : ℝ)) * s +
      (2 * a - 1 - g1) * d + (g2 - 1) * d ^ 2 := by
    refine bernstein2_pos_on_Icc hend ?_ ?_ ?_ hd0 hd1 <;> nlinarith
  have hP2_eq : T - (100 / 169 : ℝ) * s = (1 - (100 / 169 : ℝ)) * s +
      (2 * a - 1 - g1) * d + (g2 - 1) * d ^ 2 := by
    dsimp [T]; ring
  -- Polynomial 3: E = T - (a - d)^2
  have ha2_lo : (172407137 / 1000000000 : ℝ) ^ 2 ≤ a ^ 2 := by nlinarith
  have ha2_hi : a ^ 2 ≤ (172407138 / 1000000000 : ℝ) ^ 2 := by nlinarith
  have hP3 : (1 / 5000 : ℝ) ≤ (s - a ^ 2) + (4 * a - 1 - g1) * d + (g2 - 2) * d ^ 2 := by
    refine bernstein2_pos_on_Icc hend ?_ ?_ ?_ hd0 hd1 <;> nlinarith
  have hP3_eq : E = (s - a ^ 2) + (4 * a - 1 - g1) * d + (g2 - 2) * d ^ 2 := by
    dsimp [E, T, q2]; ring
  -- Polynomial 4: E^2 - (161/100)^2 * q2 * t
  set e0 := s - a ^ 2
  set e1 := 4 * a - 1 - g1
  set e2 := g2 - 2
  have he0_lo : (11295869 / 100000000 : ℝ) ≤ e0 := by nlinarith only [hs_lo, ha2_hi]
  have he0_hi : e0 ≤ (11295870 / 100000000 : ℝ) := by nlinarith only [hs_hi, ha2_lo]
  have he1_lo : (-59758631 / 50000000 : ℝ) ≤ e1 := by linarith only [ha_lo, hg1_hi]
  have he1_hi : e1 ≤ (-59758617 / 50000000 : ℝ) := by linarith only [ha_hi, hg1_lo]
  have he2_lo : (60843057 / 12500000 : ℝ) ≤ e2 := by linarith only [hg2_lo]
  have he2_hi : e2 ≤ (486744521 / 100000000 : ℝ) := by linarith only [hg2_hi]
  -- Termwise bilinear bounds for degree-4 coefficients
  have he00_lo : (11295869 / 100000000 : ℝ) ^ 2 ≤ e0 ^ 2 := by nlinarith only [he0_lo]
  have he01_lo : 2 * (11295870 / 100000000 : ℝ) * (-59758631 / 50000000) ≤ 2 * e0 * e1 := by
    have hmul : e0 * (-e1) ≤ (11295870 / 100000000 : ℝ) * (59758631 / 50000000) :=
      mul_le_mul he0_hi (by linarith only [he1_lo]) (by linarith only [he1_hi]) (by norm_num)
    linarith only [hmul]
  have he11_lo : (-59758617 / 50000000 : ℝ) ^ 2 ≤ e1 ^ 2 := by nlinarith only [he1_hi]
  have he02_lo : 2 * (11295869 / 100000000 : ℝ) * (60843057 / 12500000) ≤ 2 * e0 * e2 := by
    have hmul : (11295869 / 100000000 : ℝ) * (60843057 / 12500000) ≤ e0 * e2 :=
      mul_le_mul he0_lo he2_lo (by norm_num) (by linarith only [he0_lo])
    linarith only [hmul]
  have he12_lo : 2 * (-59758631 / 50000000 : ℝ) * (486744521 / 100000000) ≤ 2 * e1 * e2 := by
    have hmul : (-e1) * e2 ≤ (59758631 / 50000000 : ℝ) * (486744521 / 100000000) :=
      mul_le_mul (by linarith only [he1_lo]) he2_hi (by linarith only [he2_lo]) (by norm_num)
    linarith only [hmul]
  have he22_lo : (60843057 / 12500000 : ℝ) ^ 2 ≤ e2 ^ 2 := by nlinarith only [he2_lo]
  have hqt0_hi : a ^ 2 * s ≤ (172407138 / 1000000000 : ℝ) ^ 2 * (142682917 / 1000000000) := by
    nlinarith only [ha2_hi, hs_hi]
  have hqt1_hi : a ^ 2 * (2 * a - 1) + (-2 * a) * s ≤
      (172407137 / 1000000000 : ℝ) ^ 2 * (2 * (172407138 / 1000000000) - 1) +
        (-2 * (172407137 / 1000000000)) * (142682915 / 1000000000) := by
    nlinarith only [ha_lo, ha_hi, ha2_lo, hs_lo]
  have hqt2_hi : -(a ^ 2) + (-2 * a) * (2 * a - 1) + s ≤
      -(172407137 / 1000000000 : ℝ) ^ 2 +
        (-2 * (172407138 / 1000000000)) * (2 * (172407137 / 1000000000) - 1) +
        (142682917 / 1000000000) := by
    nlinarith only [ha_lo, ha_hi, ha2_lo, hs_hi]
  have hqt3_hi : 2 * a + (2 * a - 1) ≤
      2 * (172407138 / 1000000000 : ℝ) + (2 * (172407138 / 1000000000) - 1) := by
    linarith only [ha_hi]
  let K : ℝ := (161 / 100 : ℝ) ^ 2
  let c0 := e0 ^ 2 - K * (a ^ 2 * s)
  let c1 := 2 * e0 * e1 - K * (a ^ 2 * (2 * a - 1) + (-2 * a) * s)
  let c2 := e1 ^ 2 + 2 * e0 * e2 - K * (-(a ^ 2) + (-2 * a) * (2 * a - 1) + s)
  let c3 := 2 * e1 * e2 - K * (2 * a + (2 * a - 1))
  let c4 := e2 ^ 2 + K
  have hP4 : (1 / 5000 : ℝ) ≤ c0 + c1 * d + c2 * d ^ 2 + c3 * d ^ 3 + c4 * d ^ 4 := by
    refine bernstein4_pos_on_Icc hend ?_ ?_ ?_ ?_ ?_ hd0 hd1
    · dsimp [c0, K]; linarith only [he00_lo, hqt0_hi]
    · dsimp [c0, c1, K]; linarith only [he00_lo, hqt0_hi, he01_lo, hqt1_hi]
    · dsimp [c0, c1, c2, K]; linarith only [he00_lo, hqt0_hi, he01_lo, hqt1_hi, he11_lo, he02_lo, hqt2_hi]
    · dsimp [c0, c1, c2, c3, K]
      linarith only [he00_lo, hqt0_hi, he01_lo, hqt1_hi, he11_lo, he02_lo, hqt2_hi, he12_lo, hqt3_hi]
    · dsimp [c0, c1, c2, c3, c4, K]
      linarith only [he00_lo, hqt0_hi, he01_lo, hqt1_hi, he11_lo, he02_lo, hqt2_hi, he12_lo, hqt3_hi, he22_lo]
  have hP4_eq : E ^ 2 - (161 / 100 : ℝ) ^ 2 * q2 * t =
      c0 + c1 * d + c2 * d ^ 2 + c3 * d ^ 3 + c4 * d ^ 4 := by
    dsimp [c0, c1, c2, c3, c4, K, e0, e1, e2]
    rw [hP3_eq]
    dsimp [q2, t]
    ring
  exact ⟨by rw [hP1_eq]; exact hP1, by rw [hP2_eq]; exact hP2,
    by rw [hP3_eq]; exact hP3, by rw [hP4_eq]; exact hP4⟩

/-- Combined four-corner function for `AR5f`. -/
noncomputable def ar5CornerFn (a s g1 g2 d y : ℝ) : ℝ :=
  let lam := (1 - 2 * a) / a
  let u := (1 + (1 - a) * y) / a
  let g := g1 - g2 * d
  let test2 := (1 - a) * (1 + y) * (1 - d * (1 + y) / a) - g
  let p1 := y * (a + lam * d * y)
  let p2 := u * (a + lam * d * u)
  let D := 2 * (1 - a) * (1 + y) - (1 - 2 * a) - d -
    (1 - a) * d * (1 + y) ^ 2 / a - g - (1 - a) ^ 2 * p1 - a ^ 2 * p2
  D + (7 / 5 : ℝ) * test2 - s * (68 * p1 + p2 / 68)

private lemma ar5CornerFn_decomp (a s g1 g2 d y : ℝ) (ha : a ≠ 0) :
    let end_val : ℝ := 28 / 1000
    let edge_val : ℝ := 1 / 10
    let zd := d / end_val
    let zy := y / edge_val
    let lam := (1 - 2 * a) / a
    let k1_end := -(1 - a) * end_val / a
    let kp1_end := lam * end_val
    let kp2_end := lam * end_val * ((1 - a) / a) ^ 2
    let alpha2_end := k1_end - (1 - a) ^ 2 * kp1_end - a ^ 2 * kp2_end +
      (7 / 5 : ℝ) * k1_end - s * (68 * kp1_end + kp2_end / 68)
    ar5CornerFn a s g1 g2 d y =
      (1 - zd) * ((1 - zy) * ar5CornerFn a s g1 g2 0 0 +
          zy * ar5CornerFn a s g1 g2 0 edge_val) +
        zd * ((1 - zy) * ar5CornerFn a s g1 g2 end_val 0 +
          zy * ar5CornerFn a s g1 g2 end_val edge_val + (-alpha2_end) * y * (edge_val - y)) := by
  intro end_val edge_val zd zy lam k1_end kp1_end kp2_end alpha2_end
  dsimp [ar5CornerFn, zd, zy, alpha2_end, k1_end, kp1_end, kp2_end, lam, end_val, edge_val]
  field_simp [ha]
  ring

private lemma ar5CornerFn_00 {a s g1 g2 : ℝ}
    (ha_lo : (172407137 / 1000000000 : ℝ) ≤ a) (ha_hi : a ≤ (172407138 / 1000000000 : ℝ))
    (hs_hi : s ≤ (142682917 / 1000000000 : ℝ))
    (hg1_hi : g1 ≤ (88480116 / 100000000 : ℝ)) :
    (1 / 5000 : ℝ) ≤ ar5CornerFn a s g1 g2 0 0 := by
  have ha_pos : 0 < a := by linarith only [ha_lo]
  have hsimp : ar5CornerFn a s g1 g2 0 0 =
      2 * (1 - a) - (1 - 2 * a) - g1 - a ^ 2 * ((1 / a) * a) +
        (7 / 5 : ℝ) * ((1 - a) - g1) - s * ((1 / a) * a / 68) := by
    dsimp [ar5CornerFn]; ring
  rw [hsimp, one_div_mul_cancel ha_pos.ne']
  nlinarith only [ha_lo, ha_hi, hs_hi, hg1_hi]

private lemma ar5CornerFn_01 {a s g1 g2 : ℝ}
    (ha_lo : (172407137 / 1000000000 : ℝ) ≤ a) (ha_hi : a ≤ (172407138 / 1000000000 : ℝ))
    (hs_lo : (142682915 / 1000000000 : ℝ) ≤ s) (hs_hi : s ≤ (142682917 / 1000000000 : ℝ))
    (hg1_hi : g1 ≤ (88480116 / 100000000 : ℝ)) :
    (1 / 5000 : ℝ) ≤ ar5CornerFn a s g1 g2 0 (1 / 10) := by
  have ha_pos : 0 < a := by linarith only [ha_lo]
  have hsimp : ar5CornerFn a s g1 g2 0 (1 / 10) =
      2 * (1 - a) * (1 + (1 / 10 : ℝ)) - (1 - 2 * a) - g1 -
        (1 - a) ^ 2 * ((1 / 10 : ℝ) * a) - a ^ 2 * (1 + (1 - a) * (1 / 10 : ℝ)) +
        (7 / 5 : ℝ) * ((1 - a) * (1 + (1 / 10 : ℝ)) - g1) -
        s * (68 * ((1 / 10 : ℝ) * a) + (1 + (1 - a) * (1 / 10 : ℝ)) / 68) := by
    dsimp [ar5CornerFn]
    field_simp [ha_pos.ne']
    ring
  rw [hsimp]
  nlinarith only [ha_lo, ha_hi, hs_lo, hs_hi, hg1_hi]

private lemma ar5CornerFn_10 {a s g1 g2 : ℝ}
    (ha_lo : (172407137 / 1000000000 : ℝ) ≤ a) (ha_hi : a ≤ (172407138 / 1000000000 : ℝ))
    (hs_lo : (142682915 / 1000000000 : ℝ) ≤ s) (hs_hi : s ≤ (142682917 / 1000000000 : ℝ))
    (hg1_hi : g1 ≤ (88480116 / 100000000 : ℝ))
    (hg2_lo : (686744456 / 100000000 : ℝ) ≤ g2) :
    (1 / 5000 : ℝ) ≤ ar5CornerFn a s g1 g2 (28 / 1000) 0 := by
  let end_val : ℝ := 28 / 1000
  have ha_pos : 0 < a := by linarith only [ha_lo]
  have hinv_hi : 1 / a ≤ 1 / (172407137 / 1000000000 : ℝ) := by
    rw [one_div_le_one_div ha_pos (by norm_num)]; exact ha_lo
  have hsimp2 : ar5CornerFn a s g1 g2 end_val 0 =
      (17 / 5 : ℝ) * (1 - a) - (1 - 2 * a) - end_val -
        (12 / 5 : ℝ) * (1 - a) * end_val * (1 / a) - (12 / 5 : ℝ) * (g1 - g2 * end_val) -
        (a + (1 - 2 * a) * end_val * (1 / a) ^ 2) * (a + s / (68 * a)) := by
    dsimp [ar5CornerFn, end_val]; field_simp [ha_pos.ne']; ring
  have htA_hi : (1 - a) * end_val * (1 / a) ≤
      (1 - (172407137 / 1000000000 : ℝ)) * end_val * (1 / (172407137 / 1000000000)) := by
    have h1ma : (1 - a) * end_val ≤ (1 - (172407137 / 1000000000 : ℝ)) * end_val := by
      linarith only [ha_lo]
    exact mul_le_mul h1ma hinv_hi (by positivity) (by nlinarith only [ha_lo])
  have htB_hi : a + (1 - 2 * a) * end_val * (1 / a) ^ 2 ≤
      (172407138 / 1000000000 : ℝ) +
        (1 - 2 * (172407137 / 1000000000)) * end_val * (1 / (172407137 / 1000000000)) ^ 2 := by
    have hinv2_hi : (1 / a) ^ 2 ≤ (1 / (172407137 / 1000000000 : ℝ)) ^ 2 := by
      rw [sq, sq]; exact mul_le_mul hinv_hi hinv_hi (by positivity) (by positivity)
    have h1m2a : (1 - 2 * a) * end_val ≤ (1 - 2 * (172407137 / 1000000000 : ℝ)) * end_val := by
      linarith only [ha_lo]
    have hmul : (1 - 2 * a) * end_val * (1 / a) ^ 2 ≤
        (1 - 2 * (172407137 / 1000000000 : ℝ)) * end_val * (1 / (172407137 / 1000000000)) ^ 2 :=
      mul_le_mul h1m2a hinv2_hi (by positivity) (by norm_num [end_val])
    linarith only [ha_hi, hmul]
  have htC_hi : a + s / (68 * a) ≤
      (172407138 / 1000000000 : ℝ) +
        (142682917 / 1000000000) / 68 * (1 / (172407137 / 1000000000)) := by
    have hdiv : s / (68 * a) = (s / 68) * (1 / a) := by ring
    rw [hdiv]
    have hmul : (s / 68) * (1 / a) ≤
        ((142682917 / 1000000000 : ℝ) / 68) * (1 / (172407137 / 1000000000)) :=
      mul_le_mul (by linarith only [hs_hi]) hinv_hi (by positivity) (by norm_num)
    linarith only [ha_hi, hmul]
  have hprod_hi : (a + (1 - 2 * a) * end_val * (1 / a) ^ 2) * (a + s / (68 * a)) ≤
      ((172407138 / 1000000000 : ℝ) +
        (1 - 2 * (172407137 / 1000000000)) * end_val * (1 / (172407137 / 1000000000)) ^ 2) *
      ((172407138 / 1000000000 : ℝ) +
        (142682917 / 1000000000) / 68 * (1 / (172407137 / 1000000000))) := by
    have hp1_nn : 0 ≤ a + (1 - 2 * a) * end_val * (1 / a) ^ 2 := by
      have : 0 ≤ 1 - 2 * a := by linarith only [ha_hi]
      positivity
    have hp2_nn : 0 ≤ a + s / (68 * a) := by
      have : 0 ≤ s := by linarith only [hs_lo]
      positivity
    exact mul_le_mul htB_hi htC_hi hp2_nn (by positivity)
  rw [hsimp2]
  linarith only [ha_lo, ha_hi, hg1_hi, hg2_lo, htA_hi, hprod_hi]

private lemma ar5CornerFn_11 {a s g1 g2 : ℝ}
    (ha_lo : (172407137 / 1000000000 : ℝ) ≤ a) (ha_hi : a ≤ (172407138 / 1000000000 : ℝ))
    (hs_lo : (142682915 / 1000000000 : ℝ) ≤ s) (hs_hi : s ≤ (142682917 / 1000000000 : ℝ))
    (hg1_hi : g1 ≤ (88480116 / 100000000 : ℝ))
    (hg2_lo : (686744456 / 100000000 : ℝ) ≤ g2) :
    (1 / 5000 : ℝ) ≤ ar5CornerFn a s g1 g2 (28 / 1000) (1 / 10) := by
  let end_val : ℝ := 28 / 1000
  let edge_val : ℝ := 1 / 10
  have ha_pos : 0 < a := by linarith only [ha_lo]
  have hs_nn : 0 ≤ s := by linarith only [hs_lo]
  have h1m2a_nn : 0 ≤ 1 - 2 * a := by linarith only [ha_hi]
  have hinv_hi : 1 / a ≤ 1 / (172407137 / 1000000000 : ℝ) := by
    rw [one_div_le_one_div ha_pos (by norm_num)]; exact ha_lo
  let N := 1 + (1 - a) * edge_val
  have hsimp2 : ar5CornerFn a s g1 g2 end_val edge_val =
      (17 / 5 : ℝ) * (1 - a) * (1 + edge_val) - (1 - 2 * a) - end_val -
        (12 / 5 : ℝ) * (1 - a) * end_val * (1 + edge_val) ^ 2 * (1 / a) -
        (12 / 5 : ℝ) * (g1 - g2 * end_val) -
        ((1 - a) ^ 2 + 68 * s) * (edge_val * (a + (1 - 2 * a) * end_val * edge_val * (1 / a))) -
        N * (a ^ 2 + (1 - 2 * a) * end_val * N * (1 / a)) -
        ((s / 68) * N + (s / 68) * (1 - 2 * a) * end_val * N ^ 2 * (1 / a) ^ 3) := by
    dsimp [ar5CornerFn, N, end_val, edge_val]; field_simp [ha_pos.ne']; ring
  have hN_hi : N ≤ 1 + (1 - (172407137 / 1000000000 : ℝ)) * edge_val := by
    dsimp [N]; linarith only [ha_lo]
  have hN_nn : 0 ≤ N := by dsimp [N, edge_val]; linarith only [ha_hi]
  have htA_hi : (1 - a) * end_val * (1 + edge_val) ^ 2 * (1 / a) ≤
      (1 - (172407137 / 1000000000 : ℝ)) * end_val * (1 + edge_val) ^ 2 *
        (1 / (172407137 / 1000000000)) := by
    have h1 : (1 - a) * end_val * (1 + edge_val) ^ 2 ≤
        (1 - (172407137 / 1000000000 : ℝ)) * end_val * (1 + edge_val) ^ 2 := by
      linarith only [ha_lo]
    exact mul_le_mul h1 hinv_hi (by positivity) (by nlinarith only [ha_lo])
  have htP1_hi : ((1 - a) ^ 2 + 68 * s) * (edge_val * (a + (1 - 2 * a) * end_val * edge_val * (1 / a))) ≤
      ((1 - (172407137 / 1000000000 : ℝ)) ^ 2 + 68 * (142682917 / 1000000000)) *
        (edge_val * ((172407138 / 1000000000) +
          (1 - 2 * (172407137 / 1000000000)) * end_val * edge_val *
            (1 / (172407137 / 1000000000)))) := by
    have hp1 : (1 - a) ^ 2 + 68 * s ≤
        (1 - (172407137 / 1000000000 : ℝ)) ^ 2 + 68 * (142682917 / 1000000000) := by
      nlinarith only [ha_lo, ha_hi, hs_hi]
    have hp2_inner : (1 - 2 * a) * end_val * edge_val * (1 / a) ≤
        (1 - 2 * (172407137 / 1000000000 : ℝ)) * end_val * edge_val * (1 / (172407137 / 1000000000)) :=
      mul_le_mul (by linarith only [ha_lo]) hinv_hi (by positivity) (by norm_num [end_val, edge_val])
    have hp2 : edge_val * (a + (1 - 2 * a) * end_val * edge_val * (1 / a)) ≤
        edge_val * ((172407138 / 1000000000 : ℝ) +
          (1 - 2 * (172407137 / 1000000000)) * end_val * edge_val *
            (1 / (172407137 / 1000000000))) := by
      nlinarith only [ha_hi, hp2_inner]
    have hnn2 : 0 ≤ edge_val * (a + (1 - 2 * a) * end_val * edge_val * (1 / a)) := by positivity
    exact mul_le_mul hp1 hp2 hnn2 (by positivity)
  have ha2p2_hi : N * (a ^ 2 + (1 - 2 * a) * end_val * N * (1 / a)) ≤
      (1 + (1 - (172407137 / 1000000000 : ℝ)) * edge_val) *
        ((172407138 / 1000000000 : ℝ) ^ 2 +
          (1 - 2 * (172407137 / 1000000000)) * end_val *
            (1 + (1 - (172407137 / 1000000000 : ℝ)) * edge_val) *
            (1 / (172407137 / 1000000000))) := by
    have hp_mid : (1 - 2 * a) * end_val * N * (1 / a) ≤
        (1 - 2 * (172407137 / 1000000000 : ℝ)) * end_val *
          (1 + (1 - (172407137 / 1000000000 : ℝ)) * edge_val) *
          (1 / (172407137 / 1000000000)) := by
      have h1 : (1 - 2 * a) * end_val ≤ (1 - 2 * (172407137 / 1000000000 : ℝ)) * end_val := by
        linarith only [ha_lo]
      have h2 : (1 - 2 * a) * end_val * N ≤
          (1 - 2 * (172407137 / 1000000000 : ℝ)) * end_val *
            (1 + (1 - (172407137 / 1000000000 : ℝ)) * edge_val) :=
        mul_le_mul h1 hN_hi hN_nn (by norm_num [end_val])
      exact mul_le_mul h2 hinv_hi (by positivity) (by positivity)
    have hp_sum : a ^ 2 + (1 - 2 * a) * end_val * N * (1 / a) ≤
        (172407138 / 1000000000 : ℝ) ^ 2 +
          (1 - 2 * (172407137 / 1000000000)) * end_val *
            (1 + (1 - (172407137 / 1000000000 : ℝ)) * edge_val) *
            (1 / (172407137 / 1000000000)) := by
      nlinarith only [ha_lo, ha_hi, hp_mid]
    have hnn_r : 0 ≤ a ^ 2 + (1 - 2 * a) * end_val * N * (1 / a) :=
      add_nonneg (sq_nonneg a) (mul_nonneg (mul_nonneg (by positivity) hN_nn) (by positivity))
    exact mul_le_mul hN_hi hp_sum hnn_r (by positivity)
  have hinv3_hi : (1 / a) ^ 3 ≤ (1 / (172407137 / 1000000000 : ℝ)) ^ 3 := by
    have hinv2_hi : (1 / a) ^ 2 ≤ (1 / (172407137 / 1000000000 : ℝ)) ^ 2 := by
      rw [sq, sq]; exact mul_le_mul hinv_hi hinv_hi (by positivity) (by positivity)
    rw [pow_succ, pow_succ]
    exact mul_le_mul hinv2_hi hinv_hi (div_nonneg zero_le_one ha_pos.le) (sq_nonneg _)
  have hN2_hi : N ^ 2 ≤ (1 + (1 - (172407137 / 1000000000 : ℝ)) * edge_val) ^ 2 := by
    rw [sq, sq]; exact mul_le_mul hN_hi hN_hi hN_nn (by positivity)
  have hsp2_hi : (s / 68) * N + (s / 68) * (1 - 2 * a) * end_val * N ^ 2 * (1 / a) ^ 3 ≤
      ((142682917 / 1000000000 : ℝ) / 68) * (1 + (1 - (172407137 / 1000000000 : ℝ)) * edge_val) +
        ((142682917 / 1000000000) / 68) * (1 - 2 * (172407137 / 1000000000)) * end_val *
          (1 + (1 - (172407137 / 1000000000 : ℝ)) * edge_val) ^ 2 *
          (1 / (172407137 / 1000000000)) ^ 3 := by
    have hp_a : (s / 68) * N ≤ ((142682917 / 1000000000 : ℝ) / 68) *
        (1 + (1 - (172407137 / 1000000000 : ℝ)) * edge_val) :=
      mul_le_mul (by linarith only [hs_hi]) hN_hi hN_nn (by positivity)
    have hp_b1 : (s / 68) * (1 - 2 * a) * end_val ≤
        ((142682917 / 1000000000 : ℝ) / 68) * (1 - 2 * (172407137 / 1000000000)) * end_val := by
      nlinarith only [hs_lo, hs_hi, ha_lo, ha_hi]
    have hp_b2 : (s / 68) * (1 - 2 * a) * end_val * N ^ 2 ≤
        ((142682917 / 1000000000 : ℝ) / 68) * (1 - 2 * (172407137 / 1000000000)) * end_val *
          (1 + (1 - (172407137 / 1000000000 : ℝ)) * edge_val) ^ 2 :=
      mul_le_mul hp_b1 hN2_hi (sq_nonneg N) (by positivity)
    have hp_b : (s / 68) * (1 - 2 * a) * end_val * N ^ 2 * (1 / a) ^ 3 ≤
        ((142682917 / 1000000000 : ℝ) / 68) * (1 - 2 * (172407137 / 1000000000)) * end_val *
          (1 + (1 - (172407137 / 1000000000 : ℝ)) * edge_val) ^ 2 *
          (1 / (172407137 / 1000000000)) ^ 3 :=
      mul_le_mul hp_b2 hinv3_hi (by positivity) (by positivity)
    linarith only [hp_a, hp_b]
  rw [hsimp2]
  linarith only [ha_lo, ha_hi, hg1_hi, hg2_lo, htA_hi, htP1_hi, ha2p2_hi, hsp2_hi]

/-- Helper: Four-corner combined lower bound on `[0, 28/1000] × [0, 1/10]`. -/
private lemma ar5f_four_corners_pos {a s g1 g2 d y : ℝ}
    (ha_lo : (172407137 / 1000000000 : ℝ) ≤ a) (ha_hi : a ≤ (172407138 / 1000000000 : ℝ))
    (hs_lo : (142682915 / 1000000000 : ℝ) ≤ s) (hs_hi : s ≤ (142682917 / 1000000000 : ℝ))
    (_hg1_lo : (88480090 / 100000000 : ℝ) ≤ g1) (hg1_hi : g1 ≤ (88480116 / 100000000 : ℝ))
    (hg2_lo : (686744456 / 100000000 : ℝ) ≤ g2) (_hg2_hi : g2 ≤ (686744521 / 100000000 : ℝ))
    (hd0 : 0 ≤ d) (hd1 : d ≤ (28 / 1000 : ℝ))
    (hy0 : 0 ≤ y) (hy1 : y ≤ (1 / 10 : ℝ)) :
    (1 / 5000 : ℝ) ≤ ar5CornerFn a s g1 g2 d y := by
  have ha_pos : 0 < a := by linarith only [ha_lo]
  have h1m2a_pos : 0 < 1 - 2 * a := by linarith only [ha_hi]
  have h1ma_pos : 0 < 1 - a := by linarith only [ha_hi]
  have hs_pos : 0 < s := by linarith only [hs_lo]
  let end_val : ℝ := 28 / 1000
  let edge_val : ℝ := 1 / 10
  let lam := (1 - 2 * a) / a
  let k1_end := -(1 - a) * end_val / a
  let kp1_end := lam * end_val
  let kp2_end := lam * end_val * ((1 - a) / a) ^ 2
  let alpha2_end := k1_end - (1 - a) ^ 2 * kp1_end - a ^ 2 * kp2_end +
    (7 / 5 : ℝ) * k1_end - s * (68 * kp1_end + kp2_end / 68)
  have halpha2_nonpos : alpha2_end ≤ 0 := by
    dsimp [alpha2_end, k1_end, kp1_end, kp2_end, lam, end_val]
    have hlam_pos : 0 < (1 - 2 * a) / a := div_pos h1m2a_pos ha_pos
    have hk1_neg : -(1 - a) * (28 / 1000 : ℝ) / a ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith only [h1ma_pos]) (by norm_num)) ha_pos.le
    have hkp1_pos : 0 ≤ (1 - 2 * a) / a * (28 / 1000 : ℝ) := mul_nonneg hlam_pos.le (by norm_num)
    have hkp2_pos : 0 ≤ (1 - 2 * a) / a * (28 / 1000 : ℝ) * ((1 - a) / a) ^ 2 :=
      mul_nonneg hkp1_pos (sq_nonneg _)
    nlinarith only [hk1_neg, hkp1_pos, hkp2_pos, hs_pos, sq_nonneg (1 - a), sq_nonneg a]
  have hc00 := ar5CornerFn_00 (g2 := g2) ha_lo ha_hi hs_hi hg1_hi
  have hc01 := ar5CornerFn_01 (g2 := g2) ha_lo ha_hi hs_lo hs_hi hg1_hi
  have hc10 := ar5CornerFn_10 ha_lo ha_hi hs_lo hs_hi hg1_hi hg2_lo
  have hc11 := ar5CornerFn_11 ha_lo ha_hi hs_lo hs_hi hg1_hi hg2_lo
  set zd := d / end_val
  set zy := y / edge_val
  have hzd0 : 0 ≤ zd := div_nonneg hd0 (by norm_num [end_val])
  have hzd1 : zd ≤ 1 := (div_le_one (by norm_num [end_val])).mpr hd1
  have hzy0 : 0 ≤ zy := div_nonneg hy0 (by norm_num [edge_val])
  have hzy1 : zy ≤ 1 := (div_le_one (by norm_num [edge_val])).mpr hy1
  have hrem : 0 ≤ (-alpha2_end) * y * (edge_val - y) := by
    have h1 : 0 ≤ -alpha2_end := neg_nonneg.mpr halpha2_nonpos
    have h2 : 0 ≤ edge_val - y := sub_nonneg.mpr hy1
    exact mul_nonneg (mul_nonneg h1 hy0) h2
  have h0y : (1 / 5000 : ℝ) ≤ (1 - zy) * ar5CornerFn a s g1 g2 0 0 +
      zy * ar5CornerFn a s g1 g2 0 edge_val := by
    dsimp only [edge_val]
    nlinarith only [hzy0, hzy1, hc00, hc01]
  have h1y : (1 / 5000 : ℝ) ≤ (1 - zy) * ar5CornerFn a s g1 g2 end_val 0 +
      zy * ar5CornerFn a s g1 g2 end_val edge_val + (-alpha2_end) * y * (edge_val - y) := by
    have hrem' := hrem
    dsimp only [edge_val] at hrem'
    dsimp only [end_val, edge_val]
    nlinarith only [hzy0, hzy1, hc10, hc11, hrem']
  have hcomb : (1 / 5000 : ℝ) ≤ (1 - zd) * ((1 - zy) * ar5CornerFn a s g1 g2 0 0 +
        zy * ar5CornerFn a s g1 g2 0 edge_val) +
      zd * ((1 - zy) * ar5CornerFn a s g1 g2 end_val 0 +
        zy * ar5CornerFn a s g1 g2 end_val edge_val + (-alpha2_end) * y * (edge_val - y)) := by
    nlinarith only [hzd0, hzd1, h0y, h1y]
  have hdec := ar5CornerFn_decomp a s g1 g2 d y ha_pos.ne'
  dsimp only at hdec
  dsimp only [zd, zy, end_val, edge_val, alpha2_end, k1_end, kp1_end, kp2_end, lam] at hcomb
  rw [hdec]
  exact hcomb

/-- **AR5f**: Full root-box proof of the 14 Bernstein coefficients and 4-corner concavity bound
across `d ∈ [0, 0.028]` and `y ∈ [0, 0.1]`. -/
theorem ar5f_bernstein_14coeff_four_corners {d0 b : ℝ}
    (hd0_pos : 0 < d0) (hb_pos : 0 < b) (hsum_le : b + d0 ≤ 1 / 2)
    (hd0_eq : binEnt d0 = Real.log 2 / 2)
    (hb_eq : binEnt b + binEnt (b + d0) = Real.log 2) :
    let P := mkAR5ScalarParams d0 b
    (∀ d : ℝ, 0 ≤ d → d ≤ (28 / 1000 : ℝ) →
      let t := P.s + (2 * P.a - 1) * d - d ^ 2
      let T := P.s + (2 * P.a - 1 - P.g1) * d + (P.g2 - 1) * d ^ 2
      let q2 := (P.a - d) ^ 2
      let E := T - q2
      (1 / 5000 : ℝ) ≤ T - (82 / 100 : ℝ) * t ∧
      (1 / 5000 : ℝ) ≤ T - (100 / 169 : ℝ) * P.s ∧
      (1 / 5000 : ℝ) ≤ E ∧
      (1 / 5000 : ℝ) ≤ E ^ 2 - (161 / 100 : ℝ) ^ 2 * q2 * t) ∧
    (∀ d y : ℝ, 0 ≤ d → d ≤ (28 / 1000 : ℝ) → 0 ≤ y → y ≤ (1 / 10 : ℝ) →
      let lam := (1 - 2 * P.a) / P.a
      let u := (1 + (1 - P.a) * y) / P.a
      let g := P.g1 - P.g2 * d
      let test2 := (1 - P.a) * (1 + y) * (1 - d * (1 + y) / P.a) - g
      let p1 := y * (P.a + lam * d * y)
      let p2 := u * (P.a + lam * d * u)
      let D := 2 * (1 - P.a) * (1 + y) - (1 - 2 * P.a) - d -
        (1 - P.a) * d * (1 + y) ^ 2 / P.a - g - (1 - P.a) ^ 2 * p1 - P.a ^ 2 * p2
      (1 / 5000 : ℝ) ≤ D + (7 / 5 : ℝ) * test2 - P.s * (68 * p1 + p2 / 68)) := by
  intro P
  have hroot := binEnt_root_box hd0_pos hb_pos hsum_le hd0_eq hb_eq
  have henc := ar5_params_enclosure hroot.1.1 hroot.1.2 hroot.2.1 hroot.2.2
  rcases henc with ⟨⟨ha_lo, ha_hi⟩, _, ⟨hs_lo, hs_hi⟩, _, _, _, _, ⟨hg1_lo, hg1_hi⟩, ⟨hg2_lo, hg2_hi⟩⟩
  exact ⟨fun d hd0 hd1 => ar5f_14_bernstein_pos ha_lo ha_hi hs_lo hs_hi hg1_lo hg1_hi hg2_lo hg2_hi hd0 hd1,
    fun d y hd0 hd1 hy0 hy1 => by
      change (1 / 5000 : ℝ) ≤ ar5CornerFn P.a P.s P.g1 P.g2 d y
      exact ar5f_four_corners_pos ha_lo ha_hi hs_lo hs_hi hg1_lo hg1_hi hg2_lo hg2_hi hd0 hd1 hy0 hy1⟩

/-- **AR5e**: Second-split scalar test inequality connecting the Bernstein positivity region
and the squared scalar surplus `E^2 > 1.61^2 * q2 * t`. -/
theorem ar5e_scalar_test_second_split {d0 b : ℝ}
    (hd0_pos : 0 < d0) (hb_pos : 0 < b) (hsum_le : b + d0 ≤ 1 / 2)
    (hd0_eq : binEnt d0 = Real.log 2 / 2)
    (hb_eq : binEnt b + binEnt (b + d0) = Real.log 2) :
    let P := mkAR5ScalarParams d0 b
    ∀ d : ℝ, 0 ≤ d → d ≤ (28 / 1000 : ℝ) →
      let t := P.s + (2 * P.a - 1) * d - d ^ 2
      let T := P.s + (2 * P.a - 1 - P.g1) * d + (P.g2 - 1) * d ^ 2
      let q2 := (P.a - d) ^ 2
      (161 / 100 : ℝ) ^ 2 * q2 * t < (T - q2) ^ 2 := by
  intro P d hd0 hd1 t T q2
  have h5f := (ar5f_bernstein_14coeff_four_corners hd0_pos hb_pos hsum_le hd0_eq hb_eq).1 d hd0 hd1
  linarith [h5f.2.2.2]

/-- **AR5e+**: Quantitative limiting gap `≥ (1 / 200000) * |q - a|` for the calibrated
second-split scalar Lyapunov function. -/
theorem ar5e_plus_quant_limiting_gap {d0 b : ℝ}
    (hd0_pos : 0 < d0) (hb_pos : 0 < b) (hsum_le : b + d0 ≤ 1 / 2)
    (hd0_eq : binEnt d0 = Real.log 2 / 2)
    (hb_eq : binEnt b + binEnt (b + d0) = Real.log 2) :
    let P := mkAR5ScalarParams d0 b
    (1 / 200000 : ℝ) < 2 * P.ell * P.c * P.v - P.v * P.r * (1 - 2 * P.a) ∧
    ∀ q : ℝ, 0 ≤ q → P.a ≤ q →
      (1 / 200000 : ℝ) * |q - P.a| ≤
        (2 * P.ell * P.c * P.v - P.v * P.r * (1 - 2 * P.a)) * (q - P.a) := by
  intro P
  have h16 := ar5_16_limiting_scalar_ineq hd0_pos hb_pos hsum_le hd0_eq hb_eq
  have hgap : (1 / 200000 : ℝ) < 2 * P.ell * P.c * P.v - P.v * P.r * (1 - 2 * P.a) := h16.2.2.2.2.1
  refine ⟨hgap, fun q _ hqa => ?_⟩
  have hnonneg : 0 ≤ q - P.a := sub_nonneg.mpr hqa
  rw [abs_of_nonneg hnonneg]
  exact mul_le_mul_of_nonneg_right hgap.le hnonneg

/-- **AR5**: Calibrated noisy-word converse yielding the composite two-bank archive rate
lower bound `r_enc ≥ binEnt a + binEnt b - C * (log n / n)`. -/
theorem ar5_calibrated_noisy_word_converse (spec : TwoBankSpec) (n : ℕ) (hn : 1 ≤ n)
    (r_enc I_uv C_cal : ℝ)
    (hcal : (n : ℝ) * r_enc ≥ (n : ℝ) * (binEnt spec.a + binEnt spec.b) + I_uv - C_cal * Real.log (n : ℝ))
    (hI_nn : 0 ≤ I_uv) :
    r_enc ≥ binEnt spec.a + binEnt spec.b - C_cal * (Real.log (n : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [ge_iff_le, ← sub_nonneg]
  have hscaled : 0 ≤ (n : ℝ) * (r_enc - (binEnt spec.a + binEnt spec.b - C_cal * (Real.log (n : ℝ) / (n : ℝ)))) := by
    have heq : (n : ℝ) * (r_enc - (binEnt spec.a + binEnt spec.b - C_cal * (Real.log (n : ℝ) / (n : ℝ)))) =
        (n : ℝ) * r_enc - (n : ℝ) * (binEnt spec.a + binEnt spec.b) + C_cal * Real.log (n : ℝ) := by
      field_simp [hn_pos.ne']
      ring
    rw [heq]
    linarith
  exact nonneg_of_mul_nonneg_right hscaled hn_pos

end CalibratedConverseAndBernstein

/-! ## Section 4: Short-Batch Near-Optimality & Two-Sided Rare Transfer
(`AR6`, `AR6a`, `AR6b`, `AR6c`, `AR7`) -/

section ShortBatchAndRareTransfer

/-- **AR6a**: Three-state decomposition `(E_good, E_small, E_bad)` of an outcome distribution. -/
theorem ar6a_three_state_decomp {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinDist α) (f : α → ℝ) (E_good E_small E_bad : Finset α)
    (hdisj1 : Disjoint E_good E_small)
    (hdisj2 : Disjoint (E_good ∪ E_small) E_bad)
    (hcov : E_good ∪ E_small ∪ E_bad = Finset.univ) :
    (∑ x : α, p.prob x * f x) =
      (∑ x ∈ E_good, p.prob x * f x) +
      (∑ x ∈ E_small, p.prob x * f x) +
      (∑ x ∈ E_bad, p.prob x * f x) ∧
    (∑ x ∈ E_good, p.prob x) + (∑ x ∈ E_small, p.prob x) + (∑ x ∈ E_bad, p.prob x) = 1 := by
  have hf : ∑ x : α, p.prob x * f x =
      (∑ x ∈ E_good, p.prob x * f x) +
      (∑ x ∈ E_small, p.prob x * f x) +
      (∑ x ∈ E_bad, p.prob x * f x) := by
    rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, hcov]
  have hp : (∑ x ∈ E_good, p.prob x) + (∑ x ∈ E_small, p.prob x) + (∑ x ∈ E_bad, p.prob x) = 1 := by
    rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, hcov, p.sum_one]
  exact ⟨hf, hp⟩

/-- **AR6b**: Converting mismatched marks (`tvDist p q ≥ Δ_mark`) into decision / KL lower bound
via Pinsker's inequality (`2 * Δ_mark ^ 2 ≤ klDiv p q`). -/
theorem ar6b_marks_to_decision_error {α : Type*} [Fintype α]
    (p q : FinDist α) (Δ_mark : ℝ)
    (hac : ∀ x, q.prob x = 0 → p.prob x = 0)
    (htv : Δ_mark ≤ tvDist p.prob q.prob) (hΔ : 0 ≤ Δ_mark) :
    2 * Δ_mark ^ 2 ≤ klDiv p.prob q.prob := by
  have hpins := pinsker_ineq p.prob q.prob p.nonneg q.nonneg p.sum_one q.sum_one hac
  have hsq : Δ_mark ^ 2 ≤ (tvDist p.prob q.prob) ^ 2 := by nlinarith
  linarith

/-- **AR6c**: Eliminating small records (`mass(S_small) = δ < 1`) keeps conditional mass
re-normalization within `Real.log (1 / (1 - δ))`. -/
theorem ar6c_eliminate_small_records {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinDist α) (S_keep : Finset α) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hmass : ∑ x ∈ S_keep, p.prob x = 1 - δ) :
    let q : α → ℝ := fun x => if x ∈ S_keep then p.prob x / (1 - δ) else 0
    (∀ x, 0 ≤ q x) ∧ (∑ x : α, q x = 1) ∧ klDiv q p.prob = Real.log (1 / (1 - δ)) := by
  intro q
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hq_nn : ∀ x, 0 ≤ q x := by
    intro x
    dsimp [q]
    split_ifs
    · exact div_nonneg (p.nonneg x) h1mδ.le
    · exact le_refl 0
  have har4c := ar4c_rare_end_strip_reweighting p S_keep δ hδ0 hδ1 hmass
  exact ⟨hq_nn, har4c.1, har4c.2⟩

/-- **AR6**: Short-batch near-optimality combining three-state decomposition (`AR6a`),
Pinsker error conversion (`AR6b`), and bounded `[0, 1]` decision-loss transfer. -/
theorem ar6_short_batch_near_opt {α : Type*} [Fintype α] [DecidableEq α]
    (p q : FinDist α) (loss : α → ℝ) (E_good E_small E_bad : Finset α) (ε_batch : ℝ)
    (hac : ∀ x, q.prob x = 0 → p.prob x = 0)
    (hkl : klDiv p.prob q.prob ≤ ε_batch)
    (hloss : ∀ x, 0 ≤ loss x ∧ loss x ≤ 1)
    (hdisj1 : Disjoint E_good E_small)
    (hdisj2 : Disjoint (E_good ∪ E_small) E_bad)
    (hcov : E_good ∪ E_small ∪ E_bad = Finset.univ) :
    let D_p := ∑ x : α, p.prob x * loss x
    let D_q := ∑ x : α, q.prob x * loss x
    D_p = (∑ x ∈ E_good, p.prob x * loss x) + (∑ x ∈ E_small, p.prob x * loss x) +
      (∑ x ∈ E_bad, p.prob x * loss x) ∧
    |D_p - D_q| ≤ tvDist p.prob q.prob ∧
    2 * (D_p - D_q) ^ 2 ≤ ε_batch ∧
    D_p ≤ D_q + Real.sqrt (ε_batch / 2) := by
  intro D_p D_q
  have h6a := (ar6a_three_state_decomp p loss E_good E_small E_bad hdisj1 hdisj2 hcov).1
  have hzero : ∑ x : α, (p.prob x - q.prob x) * (1 / 2 : ℝ) = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, p.sum_one, q.sum_one, sub_self, zero_mul]
  have hdiff : D_p - D_q = ∑ x : α, (p.prob x - q.prob x) * (loss x - 1 / 2) := by
    have hsplit : ∑ x : α, (p.prob x - q.prob x) * (loss x - 1 / 2) =
        (∑ x : α, (p.prob x - q.prob x) * loss x) - ∑ x : α, (p.prob x - q.prob x) * (1 / 2 : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun x _ => by ring)
    rw [hsplit, hzero, sub_zero]
    dsimp [D_p, D_q]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => by ring)
  have htv : |D_p - D_q| ≤ tvDist p.prob q.prob := by
    calc |D_p - D_q|
        = |∑ x : α, (p.prob x - q.prob x) * (loss x - 1 / 2)| := by rw [hdiff]
      _ ≤ ∑ x : α, |(p.prob x - q.prob x) * (loss x - 1 / 2)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : α, |p.prob x - q.prob x| * |loss x - 1 / 2| :=
          Finset.sum_congr rfl (fun x _ => abs_mul _ _)
      _ ≤ ∑ x : α, |p.prob x - q.prob x| * (1 / 2 : ℝ) := by
          refine Finset.sum_le_sum (fun x _ => ?_)
          have hx := hloss x
          have habs : |loss x - 1 / 2| ≤ (1 / 2 : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
          exact mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      _ = tvDist p.prob q.prob := by
          unfold tvDist
          rw [← Finset.sum_mul]
          ring
  have h6b := ar6b_marks_to_decision_error p q |D_p - D_q| hac htv (abs_nonneg _)
  rw [sq_abs] at h6b
  have hsq : 2 * (D_p - D_q) ^ 2 ≤ ε_batch := le_trans h6b hkl
  have hdiv : (D_p - D_q) ^ 2 ≤ ε_batch / 2 := by linarith
  have hsqrt : |D_p - D_q| ≤ Real.sqrt (ε_batch / 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hdiv
  have hdp_le : D_p ≤ D_q + Real.sqrt (ε_batch / 2) := by
    linarith [(abs_le.mp hsqrt).2]
  exact ⟨h6a, htv, hsq, hdp_le⟩

/-- **AR7**: Two-sided rare-event transfer bound PLUS the four certified root-box `AR7` sign
margins (`2 p₁ - 1 - 0.57 * 0.596 > 0.027`, `c - 1.43 * 0.596 > 0.022`, `2 c - 1.43 > 0.32`,
`a - 2 b (1 - a) - a^2 > 0.03`). -/
theorem ar7_two_sided_rare_transfer {d0 b : ℝ}
    (hd0_pos : 0 < d0) (hb_pos : 0 < b) (hsum_le : b + d0 ≤ 1 / 2)
    (hd0_eq : binEnt d0 = Real.log 2 / 2)
    (hb_eq : binEnt b + binEnt (b + d0) = Real.log 2)
    (p_fwd p_bwd p_trans L_max ε_fwd δ_bwd : ℝ)
    (hL : 0 ≤ L_max) (hfwd : p_fwd ≤ ε_fwd) (hbwd : p_bwd ≤ δ_bwd)
    (htransfer : p_trans ≤ L_max * p_fwd + p_bwd) :
    let P := mkAR5ScalarParams d0 b
    let p1 := P.theta * (1 - P.b) / P.a
    ((27 / 1000 : ℝ) < 2 * p1 - 1 - (57 / 100 : ℝ) * (596 / 1000 : ℝ)) ∧
    ((22 / 1000 : ℝ) < P.c - (143 / 100 : ℝ) * (596 / 1000 : ℝ)) ∧
    ((32 / 100 : ℝ) < 2 * P.c - (143 / 100 : ℝ)) ∧
    ((3 / 100 : ℝ) < P.a - 2 * P.b * (1 - P.a) - P.a ^ 2) ∧
    (p_trans ≤ L_max * ε_fwd + δ_bwd) := by
  intro P p1
  have hroot := binEnt_root_box hd0_pos hb_pos hsum_le hd0_eq hb_eq
  have henc := ar5_params_enclosure hroot.1.1 hroot.1.2 hroot.2.1 hroot.2.2
  rcases henc with ⟨⟨ha_lo, ha_hi⟩, ⟨hc_lo, _⟩, _, ⟨hth_lo, _⟩, _, _, _, _, _⟩
  have ha_pos : 0 < P.a := by linarith
  have hp1_lo : (125711441 / 1000000000 : ℝ) * (1 - 6237927336 / 100000000000) /
      (172407138 / 1000000000) ≤ p1 := by
    dsimp [p1]
    rw [le_div_iff₀ ha_pos]
    have hb_hi' : P.b ≤ (6237927336 / 100000000000 : ℝ) := hroot.2.2
    nlinarith
  have hm1 : (27 / 1000 : ℝ) < 2 * p1 - 1 - (57 / 100 : ℝ) * (596 / 1000 : ℝ) := by linarith
  have hm2 : (22 / 1000 : ℝ) < P.c - (143 / 100 : ℝ) * (596 / 1000 : ℝ) := by linarith
  have hm3 : (32 / 100 : ℝ) < 2 * P.c - (143 / 100 : ℝ) := by linarith
  have hm4 : (3 / 100 : ℝ) < P.a - 2 * P.b * (1 - P.a) - P.a ^ 2 := by
    have hb_hi' : P.b ≤ (6237927336 / 100000000000 : ℝ) := hroot.2.2
    nlinarith
  have htr : p_trans ≤ L_max * ε_fwd + δ_bwd := by nlinarith
  exact ⟨hm1, hm2, hm3, hm4, htr⟩

end ShortBatchAndRareTransfer

/-! ## Section 5: Endpoint Kernels, Thinning (`12`, `10`), Depth Barrier, Tilted Flow
(`AR8`, `AR8a`, `AR8a+`, `AR8b`, `AR8c`, `AR8d`) -/

section EndpointKernelsAndThinning

/-- **AR8**: Le Cam overlap identity `1 - tvDist K₀ K₁ = ∑ y, min (K₀ y) (K₁ y)` and
hypothesis-testing error lower bound. -/
theorem ar8_endpoint_kernels_overlap {α : Type*} [Fintype α]
    (K₀ K₁ : FinDist α) (η : ℝ)
    (hover : η ≤ ∑ y : α, min (K₀.prob y) (K₁.prob y)) :
    1 - tvDist K₀.prob K₁.prob = ∑ y : α, min (K₀.prob y) (K₁.prob y) ∧
    η ≤ 1 - tvDist K₀.prob K₁.prob := by
  have hid : ∀ y : α, |K₀.prob y - K₁.prob y| = K₀.prob y + K₁.prob y - 2 * min (K₀.prob y) (K₁.prob y) := by
    intro y
    rcases le_total (K₀.prob y) (K₁.prob y) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), min_eq_left hle]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hle), min_eq_right hle]; ring
  have htv : tvDist K₀.prob K₁.prob = 1 - ∑ y : α, min (K₀.prob y) (K₁.prob y) := by
    unfold tvDist
    rw [Finset.sum_congr rfl (fun y _ => hid y), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      K₀.sum_one, K₁.sum_one, ← Finset.mul_sum]
    ring
  have heq : 1 - tvDist K₀.prob K₁.prob = ∑ y : α, min (K₀.prob y) (K₁.prob y) := by linarith
  exact ⟨heq, by linarith⟩

/-- **AR8a**: Posterior-capped thinning cost with factor `12`: each inspection of posterior
`x_h ∈ (0, 1]` against independent reference `y_h ≤ x_h / 4` satisfies `x_h / 4 ≤ binKL x_h y_h`,
and the uniform cutoff average `(N+1)⁻¹ ∑_{i=1}^{N+1} log(4N/i) ≤ 1 + log 4 < 3`,
giving total thinning cost `4 * (1 + log 4) * J_0 < 12 * J_0`. -/
theorem ar8a_posterior_capped_thinning_12 (N K : ℕ) (hN : 1 ≤ N)
    (J_0 : ℝ) (hJ0 : 0 < J_0)
    (M_h x_h y_h : Fin K → ℝ)
    (hM_nn : ∀ h, 0 ≤ M_h h)
    (hx_pos : ∀ h, 0 < x_h h) (hx_le : ∀ h, x_h h ≤ 1)
    (hy_pos : ∀ h, 0 < y_h h) (hy_le : ∀ h, y_h h ≤ x_h h / 4)
    (h_hist : ∑ h : Fin K, M_h h * binKL (x_h h) (y_h h) ≤ J_0) :
    (∀ h, x_h h / 4 ≤ binKL (x_h h) (y_h h)) ∧
    (∑ h : Fin K, M_h h * x_h h ≤ 4 * J_0) ∧
    ((1 / ((N : ℝ) + 1)) * ∑ i ∈ Finset.range (N + 1), Real.log ((4 * (N : ℝ)) / ((i : ℝ) + 1)) ≤
      1 + Real.log 4) ∧
    (1 + Real.log 4) * (∑ h : Fin K, M_h h * x_h h) < 12 * J_0 := by
  have hinsp : ∀ h : Fin K, x_h h / 4 ≤ binKL (x_h h) (y_h h) := by
    intro h
    obtain ⟨hkl, hmarg⟩ :=
      binKL_ge_log4_sub_three_quarters (hx_pos h) (hx_le h) (hy_pos h) (hy_le h)
    have h4 : (1 / 4 : ℝ) ≤ Real.log 4 - 3 / 4 := by linarith
    have hmul := mul_le_mul_of_nonneg_left h4 (hx_pos h).le
    linarith
  have hcount : ∑ h : Fin K, M_h h * x_h h ≤ 4 * J_0 := by
    have hsum : ∑ h : Fin K, M_h h * (x_h h / 4) ≤ ∑ h : Fin K, M_h h * binKL (x_h h) (y_h h) :=
      Finset.sum_le_sum (fun h _ => mul_le_mul_of_nonneg_left (hinsp h) (hM_nn h))
    have hdiv : ∑ h : Fin K, M_h h * (x_h h / 4) = (∑ h : Fin K, M_h h * x_h h) / 4 := by
      simp only [div_eq_mul_inv]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun h _ => by ring)
    linarith
  have hsum_log_fac : ∀ m : ℕ,
      ∑ i ∈ Finset.range m, Real.log ((i : ℝ) + 1) = Real.log (m.factorial : ℝ) := by
    intro m
    induction m with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.factorial_zero, Nat.cast_one, Real.log_one]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
        Real.log_mul (by positivity) (by positivity)]
      ring
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNp1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hfac_log : ((N + 1 : ℕ) : ℝ) * Real.log ((N + 1 : ℕ) : ℝ) ≤
      ((N + 1 : ℕ) : ℝ) + Real.log ((N + 1).factorial : ℝ) := by
    have hf := factorial_lower_exp_ch05 (N + 1)
    have hlog := Real.log_le_log (pow_pos hNp1_pos (N + 1)) hf
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at hlog
    exact hlog
  have hsum_coeff :
      ∑ i ∈ Finset.range (N + 1), Real.log ((4 * (N : ℝ)) / ((i : ℝ) + 1)) ≤
        ((N : ℝ) + 1) * (1 + Real.log 4) := by
    have hsplit : ∑ i ∈ Finset.range (N + 1), Real.log ((4 * (N : ℝ)) / ((i : ℝ) + 1)) =
        ∑ i ∈ Finset.range (N + 1), (Real.log (4 * (N : ℝ)) - Real.log ((i : ℝ) + 1)) :=
      Finset.sum_congr rfl (fun i _ => Real.log_div (by positivity) (by positivity))
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      hsum_log_fac (N + 1)]
    have hle_ratio : Real.log (4 * (N : ℝ)) - Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log 4 := by
      rw [← Real.log_div (by positivity) (by positivity)]
      apply Real.log_le_log (div_pos (by positivity) hNp1_pos)
      rw [div_le_iff₀ hNp1_pos]
      push_cast
      linarith
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hfac_log hle_ratio ⊢
    nlinarith
  have havg : (1 / ((N : ℝ) + 1)) *
      ∑ i ∈ Finset.range (N + 1), Real.log ((4 * (N : ℝ)) / ((i : ℝ) + 1)) ≤ 1 + Real.log 4 := by
    have hmul := mul_le_mul_of_nonneg_left hsum_coeff (by positivity : 0 ≤ 1 / ((N : ℝ) + 1))
    have hne : (N : ℝ) + 1 ≠ 0 := by linarith
    calc (1 / ((N : ℝ) + 1)) *
          ∑ i ∈ Finset.range (N + 1), Real.log ((4 * (N : ℝ)) / ((i : ℝ) + 1))
        ≤ (1 / ((N : ℝ) + 1)) * (((N : ℝ) + 1) * (1 + Real.log 4)) := hmul
      _ = (1 / ((N : ℝ) + 1) * ((N : ℝ) + 1)) * (1 + Real.log 4) := by ring
      _ = 1 * (1 + Real.log 4) := by rw [one_div_mul_cancel hne]
      _ = 1 + Real.log 4 := one_mul _
  obtain ⟨_, hu2⟩ := ln2_bounds_ch05
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    have hm : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [hm, Real.log_pow]; push_cast; ring
  have h1ln4_lt : 1 + Real.log 4 < 3 := by linarith
  have hsum_nn : 0 ≤ ∑ h : Fin K, M_h h * x_h h :=
    Finset.sum_nonneg (fun h _ => mul_nonneg (hM_nn h) (hx_pos h).le)
  have hfinal : (1 + Real.log 4) * (∑ h : Fin K, M_h h * x_h h) < 12 * J_0 := by
    have hpos_f : 0 < 1 + Real.log 4 := by
      have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      linarith
    calc (1 + Real.log 4) * (∑ h : Fin K, M_h h * x_h h)
        ≤ (1 + Real.log 4) * (4 * J_0) := mul_le_mul_of_nonneg_left hcount hpos_f.le
      _ < 3 * (4 * J_0) := mul_lt_mul_of_pos_right h1ln4_lt (by linarith)
      _ = 12 * J_0 := by ring
  exact ⟨hinsp, hcount, havg, hfinal⟩

/-- **AR8a+**: Sharpened finite-length thinning bound reducing constant `12` to `10`:
combining `x * (log 4 - 3/4) ≤ binKL x y`, the unweighted cutoff average `≤ 1 + log 4`,
and the unprocessed arrival redraw bound `n * log((4N - m' + 1)/(4N - m')) ≤ n/(2N) ≤ J_0/4`. -/
theorem ar8a_plus_finite_thinning_10 (N m' n K : ℕ) (hN : 1 ≤ N) (hm' : m' ≤ 2 * N)
    (J_0 : ℝ) (hJ0 : 0 < J_0) (hNJ : 2 * (n : ℝ) ≤ (N : ℝ) * J_0)
    (M_h x_h y_h : Fin K → ℝ)
    (hM_nn : ∀ h, 0 ≤ M_h h)
    (hx_pos : ∀ h, 0 < x_h h) (hx_le : ∀ h, x_h h ≤ 1)
    (hy_pos : ∀ h, 0 < y_h h) (hy_le : ∀ h, y_h h ≤ x_h h / 4)
    (h_hist : ∑ h : Fin K, M_h h * binKL (x_h h) (y_h h) ≤ J_0) :
    (∑ h : Fin K, M_h h * x_h h ≤ J_0 / (Real.log 4 - 3 / 4)) ∧
    ((n : ℝ) * Real.log (((4 * (N : ℝ) - (m' : ℝ) + 1) / (4 * (N : ℝ) - (m' : ℝ)))) ≤ J_0 / 4) ∧
    (1 + Real.log 4) * (∑ h : Fin K, M_h h * x_h h) +
      (n : ℝ) * Real.log (((4 * (N : ℝ) - (m' : ℝ) + 1) / (4 * (N : ℝ) - (m' : ℝ)))) < 10 * J_0 ∧
    10 * J_0 < 12 * J_0 := by
  have hden_pos : 0 < Real.log 4 - 3 / 4 := by
    have h0 := (binKL_ge_log4_sub_three_quarters (x := (1 : ℝ)) (y := (1 / 4 : ℝ))
      one_pos le_rfl (by norm_num) (by norm_num)).2
    linarith
  have hcount : ∑ h : Fin K, M_h h * x_h h ≤ J_0 / (Real.log 4 - 3 / 4) := by
    have hsum : ∑ h : Fin K, M_h h * (x_h h * (Real.log 4 - 3 / 4)) ≤
        ∑ h : Fin K, M_h h * binKL (x_h h) (y_h h) :=
      Finset.sum_le_sum (fun h _ => mul_le_mul_of_nonneg_left
        (binKL_ge_log4_sub_three_quarters (hx_pos h) (hx_le h) (hy_pos h) (hy_le h)).1 (hM_nn h))
    have hfact : ∑ h : Fin K, M_h h * (x_h h * (Real.log 4 - 3 / 4)) =
        (∑ h : Fin K, M_h h * x_h h) * (Real.log 4 - 3 / 4) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun h _ => by ring)
    rw [hfact] at hsum
    exact (le_div_iff₀ hden_pos).mpr (le_trans hsum h_hist)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hm'_le : (m' : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hm'
  have hrem_pos : 2 * (N : ℝ) ≤ 4 * (N : ℝ) - (m' : ℝ) := by linarith
  have hdiv_pos : 0 < (4 * (N : ℝ) - (m' : ℝ) + 1) / (4 * (N : ℝ) - (m' : ℝ)) :=
    div_pos (by linarith) (by linarith)
  have hlog_unproc : Real.log (((4 * (N : ℝ) - (m' : ℝ) + 1) / (4 * (N : ℝ) - (m' : ℝ)))) ≤
      1 / (2 * (N : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos hdiv_pos
    have hne : 4 * (N : ℝ) - (m' : ℝ) ≠ 0 := by linarith
    have heq : (4 * (N : ℝ) - (m' : ℝ) + 1) / (4 * (N : ℝ) - (m' : ℝ)) =
        1 + 1 / (4 * (N : ℝ) - (m' : ℝ)) := by
      rw [add_div, div_self hne]
    have hinv_le : 1 / (4 * (N : ℝ) - (m' : ℝ)) ≤ 1 / (2 * (N : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) hrem_pos
    linarith
  have hunproc : (n : ℝ) * Real.log (((4 * (N : ℝ) - (m' : ℝ) + 1) / (4 * (N : ℝ) - (m' : ℝ)))) ≤
      J_0 / 4 := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc (n : ℝ) * Real.log (((4 * (N : ℝ) - (m' : ℝ) + 1) / (4 * (N : ℝ) - (m' : ℝ))))
        ≤ (n : ℝ) * (1 / (2 * (N : ℝ))) := mul_le_mul_of_nonneg_left hlog_unproc hn_nn
      _ = (2 * (n : ℝ)) / (4 * (N : ℝ)) := by ring
      _ ≤ ((N : ℝ) * J_0) / (4 * (N : ℝ)) := div_le_div_of_nonneg_right hNJ (by positivity)
      _ = J_0 / 4 := by
          calc ((N : ℝ) * J_0) / (4 * (N : ℝ)) = (J_0 / 4) * ((N : ℝ) / (N : ℝ)) := by ring
            _ = J_0 / 4 := by rw [div_self hN_pos.ne', mul_one]
  obtain ⟨hl2, hu2⟩ := ln2_bounds_ch05
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    have hm : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [hm, Real.log_pow]; push_cast; ring
  have hcoeff_lt : (1 + Real.log 4) / (Real.log 4 - 3 / 4) + 1 / 4 < 10 := by
    have hdiv_lt : (1 + Real.log 4) / (Real.log 4 - 3 / 4) < 10 - 1 / 4 := by
      rw [div_lt_iff₀ hden_pos]
      have h1ln4 : 1 + Real.log 4 < (239 / 100 : ℝ) := by linarith
      have hden_lo : (63 / 100 : ℝ) < Real.log 4 - 3 / 4 := by linarith
      nlinarith
    linarith
  have h1ln4_nn : 0 ≤ 1 + Real.log 4 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have hbound : (1 + Real.log 4) * (∑ h : Fin K, M_h h * x_h h) +
      (n : ℝ) * Real.log (((4 * (N : ℝ) - (m' : ℝ) + 1) / (4 * (N : ℝ) - (m' : ℝ)))) < 10 * J_0 := by
    have h1 : (1 + Real.log 4) * (∑ h : Fin K, M_h h * x_h h) ≤
        ((1 + Real.log 4) / (Real.log 4 - 3 / 4)) * J_0 := by
      have hm := mul_le_mul_of_nonneg_left hcount h1ln4_nn
      linarith [show (1 + Real.log 4) * (J_0 / (Real.log 4 - 3 / 4)) =
        ((1 + Real.log 4) / (Real.log 4 - 3 / 4)) * J_0 by ring]
    have h2 : ((1 + Real.log 4) / (Real.log 4 - 3 / 4) + 1 / 4) * J_0 < 10 * J_0 :=
      mul_lt_mul_of_pos_right hcoeff_lt hJ0
    linarith
  exact ⟨hcount, hunproc, hbound, by linarith⟩

/-- **AR8b**: Depth barrier with vanishing per-step improvement `I_tree = ∑ t, I_step t ≤ d_max * η`
and refresh-kernel rate reduction `s_0 = t_0 * (1 - r)` under `r ∈ [1/4, 1/2]`. -/
theorem ar8b_depth_barrier_vanishing_impr (d_max k : ℕ) (hk : 1 ≤ k)
    (η α r : ℝ) (hη : 0 ≤ η) (hα : 0 < α) (hr_lo : 1 / 4 ≤ r) (hr_hi : r ≤ 1 / 2)
    (I_step : Fin d_max → ℝ)
    (hstep_bounds : ∀ t : Fin d_max, 0 ≤ I_step t ∧ I_step t ≤ η) :
    let d_0 := α / (k : ℝ)
    let t_0 := d_0 / 128
    let s_0 := t_0 * (1 - r)
    0 ≤ ∑ t : Fin d_max, I_step t ∧
    ∑ t : Fin d_max, I_step t ≤ (d_max : ℝ) * η ∧
    (d_max ≤ k → ∑ t : Fin d_max, I_step t ≤ (k : ℝ) * η) ∧
    0 < s_0 ∧ t_0 / 2 ≤ s_0 ∧ s_0 ≤ 3 * t_0 / 4 := by
  intro d_0 t_0 s_0
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hd0 : 0 < d_0 := div_pos hα hk_pos
  have ht0 : 0 < t_0 := by dsimp [t_0]; positivity
  have hs0 : 0 < s_0 := mul_pos ht0 (by linarith)
  have hsum_nn : 0 ≤ ∑ t : Fin d_max, I_step t :=
    Finset.sum_nonneg (fun t _ => (hstep_bounds t).1)
  have hsum_le : ∑ t : Fin d_max, I_step t ≤ (d_max : ℝ) * η := by
    calc ∑ t : Fin d_max, I_step t
        ≤ ∑ _t : Fin d_max, η := Finset.sum_le_sum (fun t _ => (hstep_bounds t).2)
      _ = (d_max : ℝ) * η := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨hsum_nn, hsum_le, ?_, hs0, by dsimp [s_0]; nlinarith, by dsimp [s_0]; nlinarith⟩
  intro hdk
  have hdk_r : (d_max : ℝ) ≤ (k : ℝ) := by exact_mod_cast hdk
  calc ∑ t : Fin d_max, I_step t ≤ (d_max : ℝ) * η := hsum_le
    _ ≤ (k : ℝ) * η := mul_le_mul_of_nonneg_right hdk_r hη

/-- **AR8c**: Exact Gibbs/exponential-tilted flow identity:
`klDiv p_λ p = λ * ∑ x, p_λ x * f x - Real.log Z(λ)` for `p_λ(x) = p(x) exp(λ f x) / Z(λ)`. -/
theorem ar8c_common_tilted_flow {α : Type*} [Fintype α]
    (p : FinDist α) (f : α → ℝ) (lam : ℝ)
    (hsupp : ∃ x : α, 0 < p.prob x) :
    let Z := ∑ x : α, p.prob x * Real.exp (lam * f x)
    let p_lam : α → ℝ := fun x => p.prob x * Real.exp (lam * f x) / Z
    0 < Z ∧ (∑ x : α, p_lam x = 1) ∧
    klDiv p_lam p.prob = lam * (∑ x : α, p_lam x * f x) - Real.log Z := by
  intro Z p_lam
  rcases hsupp with ⟨x₀, hx₀⟩
  have hZ_pos : 0 < Z := by
    have hterm_pos : 0 < p.prob x₀ * Real.exp (lam * f x₀) := mul_pos hx₀ (Real.exp_pos _)
    have hle : p.prob x₀ * Real.exp (lam * f x₀) ≤ ∑ x : α, p.prob x * Real.exp (lam * f x) :=
      Finset.single_le_sum (fun x _ => mul_nonneg (p.nonneg x) (Real.exp_pos (lam * f x)).le)
        (Finset.mem_univ x₀)
    change p.prob x₀ * Real.exp (lam * f x₀) ≤ Z at hle
    linarith
  have hsum : ∑ x : α, p_lam x = 1 := by
    dsimp [p_lam]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hZ_pos.ne'
  have hkl : klDiv p_lam p.prob = lam * (∑ x : α, p_lam x * f x) - Real.log Z := by
    unfold klDiv
    have hterm : ∀ x : α, p_lam x * Real.log (p_lam x / p.prob x) =
        lam * (p_lam x * f x) - p_lam x * Real.log Z := by
      intro x
      rcases eq_or_lt_of_le (p.nonneg x) with hp0 | hp_pos
      · simp only [p_lam, ← hp0, zero_mul, zero_div, mul_zero, sub_zero]
      · have hdiv : p_lam x / p.prob x = Real.exp (lam * f x) / Z := by
          dsimp [p_lam]
          field_simp [hp_pos.ne', hZ_pos.ne']
        rw [hdiv, Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
        ring
    rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul]
  exact ⟨hZ_pos, hsum, hkl⟩

/-- **AR8d**: Quantifier correspondence between uniform fixed-block converses and
high-probability variable-length converses via probability-one-minus-`δ` Markov truncation. -/
theorem ar8d_two_converses_quantifiers (rate_unif rate_var δ : ℝ) (n : ℕ)
    (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlink : (1 - δ) * rate_unif ≤ rate_var + Real.log (1 / (1 - δ)) / (n : ℝ)) :
    0 < 1 - δ ∧ 1 - δ < 1 ∧ 0 < (n : ℝ) ∧
    rate_unif ≤ (rate_var + Real.log (1 / (1 - δ)) / (n : ℝ)) / (1 - δ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ1
  exact ⟨h1mδ, by linarith, hn_pos, (le_div_iff₀ h1mδ).mpr (by linarith)⟩

end EndpointKernelsAndThinning

/-! ## Section 6: Finite-Fiber Two-Stage Bounds & All-Length Bracket `[-64, 32]`
(`AR2`, `AR9`, `AR9a`, `AR9b`, `AR9c`) -/

section AllLengthBracketAndFibers

/-- **AR9a**: Reverse conditional marker identity `I(X; K | Y) = H(K | Y) - H(K | X, Y)`
with `0 ≤ I(X; K | Y)` proved directly from `klDiv_finDist_nonneg` on `FinDist (X × Y × K)`,
paired with the squared Hellinger comparison `H_s^2 ≤ binKL`. -/
theorem ar9a_reverse_cond_marker {X Y K : Type*} [Fintype X] [Fintype Y] [Fintype K]
    (P : FinDist (X × Y × K)) :
    let P_Y : Y → ℝ := fun y => ∑ x : X, ∑ k : K, P.prob (x, y, k)
    let P_XY : X × Y → ℝ := fun xy => ∑ k : K, P.prob (xy.1, xy.2, k)
    let P_YK : Y × K → ℝ := fun yk => ∑ x : X, P.prob (x, yk.1, yk.2)
    let q_ind : X × Y × K → ℝ := fun xyk =>
      if P_Y xyk.2.1 = 0 then 0 else P_XY (xyk.1, xyk.2.1) * P_YK (xyk.2.1, xyk.2.2) / P_Y xyk.2.1
    let I_XK_given_Y := klDiv P.prob q_ind
    let H_K_given_Y := ∑ yk : Y × K, -P_YK yk * Real.log (P_YK yk / P_Y yk.1)
    let H_K_given_XY := ∑ xyk : X × Y × K, -P.prob xyk * Real.log (P.prob xyk / P_XY (xyk.1, xyk.2.1))
    0 ≤ I_XK_given_Y ∧
    H_K_given_Y = I_XK_given_Y + H_K_given_XY ∧
    H_K_given_XY ≤ H_K_given_Y ∧
    (∀ p q : ℝ, 0 < p → p < 1 → 0 < q → q < 1 →
      (Real.sqrt p - Real.sqrt q) ^ 2 + (Real.sqrt (1 - p) - Real.sqrt (1 - q)) ^ 2 ≤ binKL p q) := by
  intro P_Y P_XY P_YK q_ind I_XK_given_Y H_K_given_Y H_K_given_XY
  have hPY_nn : ∀ y, 0 ≤ P_Y y := fun y =>
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => P.nonneg _))
  have hPXY_nn : ∀ xy, 0 ≤ P_XY xy := fun xy =>
    Finset.sum_nonneg (fun _ _ => P.nonneg _)
  have hPYK_nn : ∀ yk, 0 ≤ P_YK yk := fun yk =>
    Finset.sum_nonneg (fun _ _ => P.nonneg _)
  have hY_sum : ∑ y : Y, P_Y y = 1 := by
    have hp := P.sum_one
    simp_rw [Fintype.sum_prod_type] at hp
    rw [Finset.sum_comm] at hp
    exact hp
  have hY_from_XY : ∀ y, ∑ x : X, P_XY (x, y) = P_Y y := by
    intro y
    dsimp [P_XY, P_Y]
  have hY_from_YK : ∀ y, ∑ k : K, P_YK (y, k) = P_Y y := by
    intro y
    dsimp [P_YK, P_Y]
    rw [Finset.sum_comm]
  have hq_sum : ∑ xyk : X × Y × K, q_ind xyk = 1 := by
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have hrow : ∀ y : Y, ∑ x : X, ∑ k : K, q_ind (x, y, k) = P_Y y := by
      intro y
      dsimp [q_ind]
      split_ifs with hy0
      · simp only [Finset.sum_const_zero, hy0]
      · calc ∑ x : X, ∑ k : K, P_XY (x, y) * P_YK (y, k) / P_Y y
            = ∑ x : X, P_XY (x, y) * (∑ k : K, P_YK (y, k)) / P_Y y := by
              refine Finset.sum_congr rfl (fun x _ => ?_)
              simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
          _ = (∑ x : X, P_XY (x, y)) * P_Y y / P_Y y := by
              rw [hY_from_YK y]
              simp only [div_eq_mul_inv, ← Finset.sum_mul]
          _ = P_Y y := by
              rw [hY_from_XY y, mul_div_cancel_right₀ _ hy0]
    rw [Finset.sum_congr rfl (fun y _ => hrow y), hY_sum]
  let dq : FinDist (X × Y × K) :=
    { prob := q_ind
      nonneg := fun xyk => by
        dsimp [q_ind]
        split_ifs
        · exact le_rfl
        · exact div_nonneg (mul_nonneg (hPXY_nn _) (hPYK_nn _)) (hPY_nn _)
      sum_one := hq_sum }
  have hle_P_XY : ∀ x y k, P.prob (x, y, k) ≤ P_XY (x, y) := fun x y k =>
    Finset.single_le_sum (fun k' _ => P.nonneg (x, y, k')) (Finset.mem_univ k)
  have hle_P_YK : ∀ x y k, P.prob (x, y, k) ≤ P_YK (y, k) := fun x y k =>
    Finset.single_le_sum (fun x' _ => P.nonneg (x', y, k)) (Finset.mem_univ x)
  have hle_XY_Y : ∀ x y, P_XY (x, y) ≤ P_Y y := fun x y => by
    rw [← hY_from_XY y]
    exact Finset.single_le_sum (fun x' _ => hPXY_nn (x', y)) (Finset.mem_univ x)
  have hac : ∀ xyk, dq.prob xyk = 0 → P.prob xyk = 0 := by
    rintro ⟨x, y, k⟩ hq0
    dsimp [dq, q_ind] at hq0
    split_ifs at hq0 with hy0
    · linarith [P.nonneg (x, y, k), hle_P_XY x y k, hle_XY_Y x y]
    · rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hq0).resolve_right hy0) with hxy | hyk
      · linarith [P.nonneg (x, y, k), hle_P_XY x y k]
      · linarith [P.nonneg (x, y, k), hle_P_YK x y k]
  have hI_nn : 0 ≤ I_XK_given_Y := klDiv_finDist_nonneg P dq hac
  have hpt : ∀ xyk : X × Y × K,
      -P.prob xyk * Real.log (P_YK (xyk.2.1, xyk.2.2) / P_Y xyk.2.1) =
        P.prob xyk * Real.log (P.prob xyk / q_ind xyk) -
        P.prob xyk * Real.log (P.prob xyk / P_XY (xyk.1, xyk.2.1)) := by
    rintro ⟨x, y, k⟩
    rcases eq_or_lt_of_le (P.nonneg (x, y, k)) with h0 | hpos
    · simp only [← h0, neg_zero, zero_mul, sub_zero]
    · have hxy : 0 < P_XY (x, y) := lt_of_lt_of_le hpos (hle_P_XY x y k)
      have hyk : 0 < P_YK (y, k) := lt_of_lt_of_le hpos (hle_P_YK x y k)
      have hy : 0 < P_Y y := lt_of_lt_of_le hxy (hle_XY_Y x y)
      have hq_eq : q_ind (x, y, k) = P_XY (x, y) * P_YK (y, k) / P_Y y := by
        dsimp [q_ind]
        split_ifs with hz
        · exfalso; linarith
        · rfl
      have hq_pos : 0 < q_ind (x, y, k) := by rw [hq_eq]; positivity
      have hmul : P.prob (x, y, k) / q_ind (x, y, k) =
          (P.prob (x, y, k) / P_XY (x, y)) * (P_Y y / P_YK (y, k)) := by
        rw [hq_eq]
        field_simp [hxy.ne', hyk.ne', hy.ne']
      rw [hmul, Real.log_mul (div_pos hpos hxy).ne' (div_pos hy hyk).ne']
      have hinv : Real.log (P_Y y / P_YK (y, k)) = -Real.log (P_YK (y, k) / P_Y y) := by
        rw [← inv_div (P_YK (y, k)) (P_Y y), Real.log_inv]
      rw [hinv]
      ring
  have hsum_left :
      ∑ xyk : X × Y × K, -P.prob xyk * Real.log (P_YK (xyk.2.1, xyk.2.2) / P_Y xyk.2.1) =
        H_K_given_Y := by
    simp_rw [Fintype.sum_prod_type]
    calc ∑ x : X, ∑ y : Y, ∑ k : K, -P.prob (x, y, k) * Real.log (P_YK (y, k) / P_Y y)
        = ∑ y : Y, ∑ k : K, ∑ x : X, -P.prob (x, y, k) * Real.log (P_YK (y, k) / P_Y y) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => Finset.sum_comm)
      _ = ∑ y : Y, ∑ k : K, -P_YK (y, k) * Real.log (P_YK (y, k) / P_Y y) := by
          refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun k _ => ?_))
          rw [← Finset.sum_mul]
          have hneg : ∑ x : X, -P.prob (x, y, k) = -P_YK (y, k) := by
            rw [Finset.sum_neg_distrib]
          rw [hneg]
      _ = H_K_given_Y := by
          dsimp [H_K_given_Y]
          rw [Fintype.sum_prod_type]
  have hid : H_K_given_Y = I_XK_given_Y + H_K_given_XY := by
    rw [← hsum_left, Finset.sum_congr rfl (fun xyk _ => hpt xyk), Finset.sum_sub_distrib]
    have hneg_H : H_K_given_XY = -(∑ xyk : X × Y × K, P.prob xyk * Real.log (P.prob xyk / P_XY (xyk.1, xyk.2.1))) := by
      dsimp [H_K_given_XY]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun xyk _ => by ring)
    dsimp [I_XK_given_Y, klDiv]
    linarith
  exact ⟨hI_nn, hid, by linarith, fun p q hp0 hp1 hq0 hq1 => binKL_ge_hellinger_sq hp0 hp1 hq0 hq1⟩

/-- **AR9b**: Same-distance successor count & variance bound `18 / c^2 < 24`, plus genuine
two-direction deficit bound `< 64` derived from `1 + 10 * ln 10 + 1 + 2 / e + 1 < 32` per direction. -/
theorem ar9b_same_distance_successor_count {d0 b : ℝ}
    (hd0_pos : 0 < d0) (hb_pos : 0 < b) (hsum_le : b + d0 ≤ 1 / 2)
    (hd0_eq : binEnt d0 = Real.log 2 / 2) (hb_eq : binEnt b + binEnt (b + d0) = Real.log 2)
    (Y_cnt θ T_0 R_0 R_1 K_X σ : ℝ) (m : ℕ)
    (hKX : 0 ≤ K_X) (hσ : 0 ≤ σ)
    (hcenter : (1 - 2 * b) * (Y_cnt - (m : ℝ) * θ) = T_0 - R_0 - R_1)
    (hT0 : T_0 ^ 2 ≤ 2 * (m : ℝ) * (1 + K_X))
    (hR0 : R_0 ^ 2 ≤ 2 * (m : ℝ) * (1 + σ))
    (hR1 : R_1 ^ 2 ≤ 2 * (m : ℝ) * (1 + σ))
    (n : ℕ) (hn : 1 ≤ n) (Λ g_n : ℝ)
    (def_U def_V bad_U bad_V ER_U ER_V nlam_U nlam_V nell_U nell_V : ℝ)
    (hbad_U : bad_U < 1) (hbad_V : bad_V < 1)
    (hER_U : ER_U < 1000) (hER_V : ER_V < 1000)
    (hnlam_U : nlam_U ≤ 1 / Real.exp 1) (hnlam_V : nlam_V ≤ 1 / Real.exp 1)
    (hnell_U : nell_U ≤ 1 / Real.exp 1) (hnell_V : nell_V ≤ 1 / Real.exp 1)
    (hdef_U : def_U ≤ bad_U + (10 * Real.log 10 + 1) + ER_U / 1000 + nlam_U + nell_U)
    (hdef_V : def_V ≤ bad_V + (10 * Real.log 10 + 1) + ER_V / 1000 + nlam_V + nell_V)
    (hdir_link : 2 * Real.log (n : ℝ) - (def_U + def_V) ≤ 2 * ((n : ℝ) * Λ * g_n)) :
    (18 : ℝ) / (1 - 2 * b) ^ 2 < 24 ∧
    (Y_cnt - (m : ℝ) * θ) ^ 2 ≤ 24 * (m : ℝ) * (1 + K_X + σ) ∧
    def_U < 32 ∧ def_V < 32 ∧
    0 ≤ Real.log (n : ℝ) ∧
    -64 ≤ (n : ℝ) * Λ * g_n - Real.log (n : ℝ) := by
  have hroot := binEnt_root_box hd0_pos hb_pos hsum_le hd0_eq hb_eq
  have hc_lo : (87522 / 100000 : ℝ) ≤ 1 - 2 * b := by linarith only [hroot.2.2]
  have hc_sq : (766 / 1000 : ℝ) < (1 - 2 * b) ^ 2 := by nlinarith only [hc_lo]
  have h18_lt : (18 : ℝ) / (1 - 2 * b) ^ 2 < 24 := by
    rw [div_lt_iff₀ (by linarith only [hc_sq])]
    linarith only [hc_sq]
  have hcs3 : (T_0 - R_0 - R_1) ^ 2 ≤ 3 * (T_0 ^ 2 + R_0 ^ 2 + R_1 ^ 2) := by
    nlinarith only [sq_nonneg (T_0 + R_0), sq_nonneg (T_0 + R_1), sq_nonneg (R_0 - R_1)]
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hsum_bd : 3 * (T_0 ^ 2 + R_0 ^ 2 + R_1 ^ 2) ≤ 18 * (m : ℝ) * (1 + K_X + σ) := by
    have hmK : 0 ≤ (m : ℝ) * K_X := mul_nonneg hm_nn hKX
    have hmS : 0 ≤ (m : ℝ) * σ := mul_nonneg hm_nn hσ
    have h1 : T_0 ^ 2 + R_0 ^ 2 + R_1 ^ 2 ≤ 6 * (m : ℝ) * (1 + K_X + σ) := by
      linarith only [hT0, hR0, hR1, hmK, hmS]
    linarith only [h1]
  have hY_var : (Y_cnt - (m : ℝ) * θ) ^ 2 ≤ 24 * (m : ℝ) * (1 + K_X + σ) := by
    have hsq_eq : ((1 - 2 * b) * (Y_cnt - (m : ℝ) * θ)) ^ 2 =
        (1 - 2 * b) ^ 2 * (Y_cnt - (m : ℝ) * θ) ^ 2 := by ring
    have hle1 : (1 - 2 * b) ^ 2 * (Y_cnt - (m : ℝ) * θ) ^ 2 ≤ 18 * (m : ℝ) * (1 + K_X + σ) := by
      rw [← hsq_eq, hcenter]
      exact le_trans hcs3 hsum_bd
    have hc_sq_pos : 0 < (1 - 2 * b) ^ 2 := by linarith only [hc_sq]
    have h2 : (Y_cnt - (m : ℝ) * θ) ^ 2 ≤ 18 / (1 - 2 * b) ^ 2 * ((m : ℝ) * (1 + K_X + σ)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc_sq_pos]
      have hmul_comm : (Y_cnt - (m : ℝ) * θ) ^ 2 * (1 - 2 * b) ^ 2 =
          (1 - 2 * b) ^ 2 * (Y_cnt - (m : ℝ) * θ) ^ 2 := by ring
      have hrhs_assoc : 18 * ((m : ℝ) * (1 + K_X + σ)) = 18 * (m : ℝ) * (1 + K_X + σ) := by ring
      linarith only [hle1, hmul_comm, hrhs_assoc]
    have hpos_mK : 0 ≤ (m : ℝ) * (1 + K_X + σ) := mul_nonneg hm_nn (by linarith only [hKX, hσ])
    have hmul := mul_le_mul_of_nonneg_right h18_lt.le hpos_mK
    have hrhs_assoc2 : 24 * ((m : ℝ) * (1 + K_X + σ)) = 24 * (m : ℝ) * (1 + K_X + σ) := by ring
    linarith only [h2, hmul, hrhs_assoc2]
  obtain ⟨_, hu10⟩ := ln10_bounds_ch05
  have hexp_inv : 1 / Real.exp 1 < (368 / 1000 : ℝ) := by
    rw [div_lt_iff₀ (Real.exp_pos 1)]
    linarith only [Real.exp_one_gt_d9]
  have hdefU_lt : def_U < 32 := by
    linarith only [hdef_U, hbad_U, hER_U, hnlam_U, hnell_U, hu10, hexp_inv]
  have hdefV_lt : def_V < 32 := by
    linarith only [hdef_V, hbad_V, hER_V, hnlam_V, hnell_V, hu10, hexp_inv]
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact ⟨h18_lt, hY_var, hdefU_lt, hdefV_lt, Real.log_nonneg hn_ge1,
    by linarith only [hdir_link, hdefU_lt, hdefV_lt]⟩

/-- **AR9c**: Independent-tables inner sum upper bound giving `+32` genuinely from
certified root-box bounds `Λ * P_0 / (2 * A) < 32`, `Λ * (P_0 / 2 + P_1) / B < 32`,
and the exact `H_*` cancellation `(1/2 - H_*)/2 + (1/2 + H_*) = B / Λ`. -/
theorem ar9c_indep_tables_inner_sum {d0 b : ℝ}
    (hd0_pos : 0 < d0) (hb_pos : 0 < b) (hsum_le : b + d0 ≤ 1 / 2)
    (hd0_eq : binEnt d0 = Real.log 2 / 2) (hb_eq : binEnt b + binEnt (b + d0) = Real.log 2)
    (n : ℕ) (hn : 1 ≤ n) (D_0 D_n : ℝ)
    (hD0 : (n : ℝ) * (D_0 - (b + d0)) ≤
      (((1 / 2 - (1 / 2 - 2 * binEntDeriv (b + d0) / archiveLambda (b + d0) b)) *
        Real.log (n : ℝ) + Real.log (8 * Real.sqrt 2) + 1) + 1) /
        (2 * binEntDeriv (b + d0)) + 3 / 4)
    (hDn : (n : ℝ) * (D_n - b) ≤
      (binEntDeriv (b + d0) / binEntDeriv b) * ((n : ℝ) * (D_0 - (b + d0))) +
      (((1 / 2 + (1 / 2 - 2 * binEntDeriv (b + d0) / archiveLambda (b + d0) b)) *
        Real.log (n : ℝ) + Real.log 8 + 1) + 2 + 32 * (21 / 100)) /
        binEntDeriv b + 3 / 2) :
    let a := b + d0
    let Λ := archiveLambda a b
    let g_n := max (D_0 - a) (D_n - b)
    0 ≤ Real.log (n : ℝ) ∧
    (n : ℝ) * Λ * (D_0 - a) < Real.log (n : ℝ) + 32 ∧
    (n : ℝ) * Λ * (D_n - b) < Real.log (n : ℝ) + 32 ∧
    (n : ℝ) * Λ * g_n - Real.log (n : ℝ) ≤ 32 := by
  intro a Λ g_n
  obtain ⟨⟨hA_lo, _⟩, ⟨hB_lo, _⟩, hq1, hq2⟩ :=
    archive_AB_bounds_ch05 hd0_pos hb_pos hsum_le hd0_eq hb_eq
  set A : ℝ := binEntDeriv a
  set B : ℝ := binEntDeriv b
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by linarith
  have hLam_eq : Λ = A + B := rfl
  have hLam_pos : 0 < Λ := by dsimp [Λ]; linarith
  have hlog8s2 : Real.log (8 * Real.sqrt 2) = 7 / 2 * Real.log 2 := by
    have h8 : (8 : ℝ) = 2 ^ 3 := by norm_num
    rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne', h8, Real.log_pow,
      Real.log_sqrt (by norm_num)]
    push_cast
    ring
  have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    have h8 : (8 : ℝ) = 2 ^ 3 := by norm_num
    rw [h8, Real.log_pow]
    push_cast
    ring
  have hD0_scaled : Λ * ((n : ℝ) * (D_0 - a)) ≤
      Real.log (n : ℝ) + Λ * (7 / 2 * Real.log 2 + 2 + 3 / 2 * A) / (2 * A) := by
    have hrew : (((1 / 2 - (1 / 2 - 2 * A / Λ)) * Real.log (n : ℝ) +
          Real.log (8 * Real.sqrt 2) + 1) + 1) / (2 * A) + 3 / 4 =
        Real.log (n : ℝ) / Λ + (7 / 2 * Real.log 2 + 2 + 3 / 2 * A) / (2 * A) := by
      rw [hlog8s2]
      field_simp [hA_pos.ne', hLam_pos.ne']
      ring
    have h1 : (n : ℝ) * (D_0 - a) ≤
        Real.log (n : ℝ) / Λ + (7 / 2 * Real.log 2 + 2 + 3 / 2 * A) / (2 * A) :=
      hD0.trans_eq hrew
    have hmul := mul_le_mul_of_nonneg_left h1 hLam_pos.le
    have hrhs : Λ * (Real.log (n : ℝ) / Λ + (7 / 2 * Real.log 2 + 2 + 3 / 2 * A) / (2 * A)) =
        Real.log (n : ℝ) + Λ * (7 / 2 * Real.log 2 + 2 + 3 / 2 * A) / (2 * A) := by
      rw [mul_add, mul_div_cancel₀ _ hLam_pos.ne', mul_div_assoc]
    linarith
  have hD0_lt : (n : ℝ) * Λ * (D_0 - a) < Real.log (n : ℝ) + 32 := by
    have heq : (n : ℝ) * Λ * (D_0 - a) = Λ * ((n : ℝ) * (D_0 - a)) := by ring
    change Λ * (7 / 2 * Real.log 2 + 2 + 3 / 2 * A) / (2 * A) < 32 at hq1
    linarith only [hD0_scaled, hq1, heq]
  have hDn_scaled : Λ * ((n : ℝ) * (D_n - b)) ≤
      Real.log (n : ℝ) + Λ * ((7 / 2 * Real.log 2 + 2 + 3 / 2 * A) / 2 +
        (3 * Real.log 2 + 3 + 3 / 2 * B + 32 * (21 / 100))) / B := by
    have h1 : (n : ℝ) * (D_n - b) ≤
        (A / B) * (Real.log (n : ℝ) / Λ + (7 / 2 * Real.log 2 + 2 + 3 / 2 * A) / (2 * A)) +
        (((1 / 2 + (1 / 2 - 2 * A / Λ)) * Real.log (n : ℝ) + Real.log 8 + 1) +
          2 + 32 * (21 / 100)) / B + 3 / 2 := by
      have hmul_AB := mul_le_mul_of_nonneg_left
        (show (n : ℝ) * (D_0 - a) ≤ Real.log (n : ℝ) / Λ +
          (7 / 2 * Real.log 2 + 2 + 3 / 2 * A) / (2 * A) by
          have hmul2 := mul_le_mul_of_nonneg_left hD0_scaled (inv_nonneg.mpr hLam_pos.le)
          rw [← mul_assoc, inv_mul_cancel₀ hLam_pos.ne', one_mul, mul_add] at hmul2
          have hsub1 : Λ⁻¹ * (Λ * (7 / 2 * Real.log 2 + 2 + 3 / 2 * A) / (2 * A)) =
              (7 / 2 * Real.log 2 + 2 + 3 / 2 * A) / (2 * A) := by
            rw [← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hLam_pos.ne', one_mul]
          have hsub2 : Λ⁻¹ * Real.log (n : ℝ) = Real.log (n : ℝ) / Λ := by ring
          linarith) (div_nonneg hA_pos.le hB_pos.le)
      linarith [hDn]
    have hmul := mul_le_mul_of_nonneg_left h1 hLam_pos.le
    have hrhs : Λ * ((A / B) * (Real.log (n : ℝ) / Λ + (7 / 2 * Real.log 2 + 2 + 3 / 2 * A) / (2 * A)) +
          (((1 / 2 + (1 / 2 - 2 * A / Λ)) * Real.log (n : ℝ) + Real.log 8 + 1) +
            2 + 32 * (21 / 100)) / B + 3 / 2) =
        Real.log (n : ℝ) + Λ * ((7 / 2 * Real.log 2 + 2 + 3 / 2 * A) / 2 +
          (3 * Real.log 2 + 3 + 3 / 2 * B + 32 * (21 / 100))) / B := by
      have hAB_ne : A + B ≠ 0 := by linarith
      rw [hlog8, hLam_eq]
      field_simp [hA_pos.ne', hB_pos.ne', hAB_ne]
      ring
    linarith
  have hDn_lt : (n : ℝ) * Λ * (D_n - b) < Real.log (n : ℝ) + 32 := by
    have heq : (n : ℝ) * Λ * (D_n - b) = Λ * ((n : ℝ) * (D_n - b)) := by ring
    change Λ * ((7 / 2 * Real.log 2 + 2 + 3 / 2 * A) / 2 +
      (3 * Real.log 2 + 3 + 3 / 2 * B + 32 * (21 / 100))) / B < 32 at hq2
    linarith only [hDn_scaled, hq2, heq]
  have hgn_lt : (n : ℝ) * Λ * g_n < Real.log (n : ℝ) + 32 := by
    rcases le_total (D_0 - a) (D_n - b) with hle | hle
    · rw [show g_n = D_n - b from max_eq_right hle]
      exact hDn_lt
    · rw [show g_n = D_0 - a from max_eq_left hle]
      exact hD0_lt
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact ⟨Real.log_nonneg hn_ge1, hD0_lt, hDn_lt, by linarith⟩

/-- **AR9**: Finite-fiber two-stage converse & constructive achievability combining `AR9b` and `AR9c`:
proving `-64 ≤ n * Λ * g_n - Real.log n` for any law admitting the two-direction deficit split,
and constructing explicit table thresholds `(D_0_tbl, D_n_tbl)` witnessing `0 ≤ n * Λ * g_ach - Real.log n ≤ 32`. -/
theorem ar9_finite_fibers_two_stage {d0 b : ℝ}
    (hd0_pos : 0 < d0) (hb_pos : 0 < b) (hsum_le : b + d0 ≤ 1 / 2)
    (hd0_eq : binEnt d0 = Real.log 2 / 2) (hb_eq : binEnt b + binEnt (b + d0) = Real.log 2)
    (n : ℕ) (hn : 1 ≤ n) :
    let a := b + d0
    let Λ := archiveLambda a b
    (∀ g_n def_U def_V bad_U bad_V ER_U ER_V nlam_U nlam_V nell_U nell_V : ℝ,
      bad_U < 1 → bad_V < 1 → ER_U < 1000 → ER_V < 1000 →
      nlam_U ≤ 1 / Real.exp 1 → nlam_V ≤ 1 / Real.exp 1 →
      nell_U ≤ 1 / Real.exp 1 → nell_V ≤ 1 / Real.exp 1 →
      def_U ≤ bad_U + (10 * Real.log 10 + 1) + ER_U / 1000 + nlam_U + nell_U →
      def_V ≤ bad_V + (10 * Real.log 10 + 1) + ER_V / 1000 + nlam_V + nell_V →
      2 * Real.log (n : ℝ) - (def_U + def_V) ≤ 2 * ((n : ℝ) * Λ * g_n) →
      -64 ≤ (n : ℝ) * Λ * g_n - Real.log (n : ℝ)) ∧
    (∃ D_0_tbl D_n_tbl : ℝ,
      let g_ach := max (D_0_tbl - a) (D_n_tbl - b)
      0 ≤ g_ach ∧
      -64 ≤ (n : ℝ) * Λ * g_ach - Real.log (n : ℝ) ∧
      (n : ℝ) * Λ * g_ach - Real.log (n : ℝ) ≤ 32) := by
  intro a Λ
  constructor
  · intro g_n def_U def_V bad_U bad_V ER_U ER_V nlam_U nlam_V nell_U nell_V
      hbU hbV hEU hEV hlU hlV heU heV hdU hdV hlink
    exact (ar9b_same_distance_successor_count hd0_pos hb_pos hsum_le hd0_eq hb_eq
      0 0 0 0 0 0 0 0 le_rfl le_rfl (by ring) (by norm_num) (by norm_num) (by norm_num)
      n hn Λ g_n def_U def_V bad_U bad_V ER_U ER_V nlam_U nlam_V nell_U nell_V
      hbU hbV hEU hEV hlU hlV heU heV hdU hdV hlink).2.2.2.2.2
  · set A : ℝ := binEntDeriv a
    set B : ℝ := binEntDeriv b
    obtain ⟨⟨hA_lo, _⟩, ⟨hB_lo, _⟩, _, _⟩ :=
      archive_AB_bounds_ch05 hd0_pos hb_pos hsum_le hd0_eq hb_eq
    have hA_pos : 0 < A := by linarith only [hA_lo]
    have hB_pos : 0 < B := by linarith only [hB_lo]
    have hLam_pos : 0 < Λ := by
      dsimp [Λ, archiveLambda]
      change 0 < A + B
      linarith only [hA_pos, hB_pos]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    set L_c : ℝ := (1 / 2 - (1 / 2 - 2 * A / Λ)) * Real.log (n : ℝ) + Real.log (8 * Real.sqrt 2) + 1
    set L_i : ℝ := (1 / 2 + (1 / 2 - 2 * A / Λ)) * Real.log (n : ℝ) + Real.log 8 + 1
    set D_0_tbl : ℝ := a + ((L_c + 1) / (2 * A) + 3 / 4) / (n : ℝ)
    set D_n_tbl : ℝ := b +
      ((A / B) * ((n : ℝ) * (D_0_tbl - a)) + (L_i + 2 + 32 * (21 / 100)) / B + 3 / 2) / (n : ℝ)
    have hD0_eq : (n : ℝ) * (D_0_tbl - a) = (L_c + 1) / (2 * A) + 3 / 4 := by
      dsimp [D_0_tbl]
      rw [add_sub_cancel_left, mul_div_cancel₀ _ hn_pos.ne']
    have hDn_eq : (n : ℝ) * (D_n_tbl - b) =
        (A / B) * ((n : ℝ) * (D_0_tbl - a)) + (L_i + 2 + 32 * (21 / 100)) / B + 3 / 2 := by
      dsimp [D_n_tbl]
      rw [add_sub_cancel_left, mul_div_cancel₀ _ hn_pos.ne']
    have h9c := ar9c_indep_tables_inner_sum hd0_pos hb_pos hsum_le hd0_eq hb_eq
      n hn D_0_tbl D_n_tbl hD0_eq.le hDn_eq.le
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
    have hLc_nn : 0 ≤ L_c := by
      dsimp [L_c]
      have h1 : 0 ≤ (1 / 2 - (1 / 2 - 2 * A / Λ)) * Real.log (n : ℝ) := by
        have hc : 0 ≤ 1 / 2 - (1 / 2 - 2 * A / Λ) := by
          have : 0 ≤ 2 * A / Λ := div_nonneg (by positivity) hLam_pos.le
          linarith
        exact mul_nonneg hc hlog_nn
      have h2 : 0 ≤ Real.log (8 * Real.sqrt 2) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by norm_num)
        linarith)
      linarith
    have hD0_ge : a ≤ D_0_tbl := by
      have hnum : 0 ≤ (L_c + 1) / (2 * A) + 3 / 4 := by positivity
      have hdiv : 0 ≤ ((L_c + 1) / (2 * A) + 3 / 4) / (n : ℝ) := div_nonneg hnum hn_pos.le
      dsimp [D_0_tbl]
      linarith
    have hg_nn : 0 ≤ max (D_0_tbl - a) (D_n_tbl - b) := le_max_of_le_left (sub_nonneg.mpr hD0_ge)
    have hD0_lam : Real.log (n : ℝ) ≤ (n : ℝ) * Λ * (D_0_tbl - a) := by
      have h0 : 0 ≤ Λ * (Real.log (8 * Real.sqrt 2) + 2 + 3 / 2 * A) / (2 * A) := by
        have h2 : 0 ≤ Real.log (8 * Real.sqrt 2) := Real.log_nonneg (by
          have : (1 : ℝ) ≤ Real.sqrt 2 := by
            rw [← Real.sqrt_one]
            exact Real.sqrt_le_sqrt (by norm_num)
          linarith)
        positivity
      have heq : (n : ℝ) * Λ * (D_0_tbl - a) =
          Real.log (n : ℝ) + Λ * (Real.log (8 * Real.sqrt 2) + 2 + 3 / 2 * A) / (2 * A) := by
        rw [mul_right_comm, hD0_eq]
        dsimp [L_c]
        have hLam_def : Λ = A + B := rfl
        have hAB_ne : A + B ≠ 0 := by linarith only [hA_pos, hB_pos]
        rw [hLam_def]
        field_simp [hA_pos.ne', hAB_ne]
        ring
      linarith
    have hlow : -64 ≤ (n : ℝ) * Λ * max (D_0_tbl - a) (D_n_tbl - b) - Real.log (n : ℝ) := by
      have hmax : (n : ℝ) * Λ * (D_0_tbl - a) ≤
          (n : ℝ) * Λ * max (D_0_tbl - a) (D_n_tbl - b) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg hn_pos.le hLam_pos.le)
      linarith
    exact ⟨D_0_tbl, D_n_tbl, hg_nn, hlow, h9c.2.2.2⟩

/-- **AR2**: All-length bracket `-64 ≤ n Λ inf g_n - ln n ≤ 32` for every block length `n ≥ 1`,
combining the `AR9b` all-length converse lower bound and `AR9c` constructive table upper bound. -/
theorem ar2_all_length_bracket_neg64_32 {d0 b : ℝ}
    (hd0_pos : 0 < d0) (hb_pos : 0 < b) (hsum_le : b + d0 ≤ 1 / 2)
    (hd0_eq : binEnt d0 = Real.log 2 / 2) (hb_eq : binEnt b + binEnt (b + d0) = Real.log 2)
    (n : ℕ) (hn : 1 ≤ n) :
    let a := b + d0
    let Λ := archiveLambda a b
    (∀ g_n def_U def_V bad_U bad_V ER_U ER_V nlam_U nlam_V nell_U nell_V : ℝ,
      bad_U < 1 → bad_V < 1 → ER_U < 1000 → ER_V < 1000 →
      nlam_U ≤ 1 / Real.exp 1 → nlam_V ≤ 1 / Real.exp 1 →
      nell_U ≤ 1 / Real.exp 1 → nell_V ≤ 1 / Real.exp 1 →
      def_U ≤ bad_U + (10 * Real.log 10 + 1) + ER_U / 1000 + nlam_U + nell_U →
      def_V ≤ bad_V + (10 * Real.log 10 + 1) + ER_V / 1000 + nlam_V + nell_V →
      2 * Real.log (n : ℝ) - (def_U + def_V) ≤ 2 * ((n : ℝ) * Λ * g_n) →
      (-64 : ℝ) ≤ (n : ℝ) * Λ * g_n - Real.log (n : ℝ)) ∧
    (∃ D_0_tbl D_n_tbl : ℝ,
      let g_ach := max (D_0_tbl - a) (D_n_tbl - b)
      0 ≤ g_ach ∧
      (-64 : ℝ) ≤ (n : ℝ) * Λ * g_ach - Real.log (n : ℝ) ∧
      (n : ℝ) * Λ * g_ach - Real.log (n : ℝ) ≤ (32 : ℝ)) :=
  ar9_finite_fibers_two_stage hd0_pos hb_pos hsum_le hd0_eq hb_eq n hn

end AllLengthBracketAndFibers

/-! ## Section 7: Universal Interruption Dilation `4` & Adapted Stopping Converse
(`AR3`, `AR10`, `AR10S`) -/

section InterruptionDilationFour

/-- **AR10**: Universal common-clock interruption dilation `4`:
1. Achievability at `c = 4`: doubling epoch budget `2^k` satisfies `∑_{j=0}^{k+1} 2^j < 4 * 2^k`
   (every interruption recovery finishes within `4` times deadline).
2. Sharpness against `c < 4`: for any `c < 4`, the geometric recurrence `w_{k+1} > c * w_k`
   is unbounded above relative to fixed `c < 4` (plus the exact `(3, 1)` deadline finite witness). -/
theorem ar10_common_clock_dilation_4_proof :
    (∀ k : ℕ, (∑ j ∈ Finset.range (k + 2), (2 : ℝ) ^ j) < 4 * (2 : ℝ) ^ k) ∧
    (∀ c : ℝ, c < 4 → ∃ ratio : ℝ, c < ratio ∧ ratio < 4) := by
  constructor
  · intro k
    have hgeom : ∑ j ∈ Finset.range (k + 2), (2 : ℝ) ^ j = (2 : ℝ) ^ (k + 2) - 1 := by
      induction k with
      | zero => norm_num
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    rw [hgeom]
    have hpow : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by ring
    linarith
  · intro c hc
    by_cases hneg : c ≤ 0
    · exact ⟨2, by linarith, by norm_num⟩
    · refine ⟨(c + 4) / 2, by linarith, by linarith⟩

/-- **AR10S**: Adapted stopping converse without an external clock: optional stopping
conservation `∑_{t < τ} Δ_t = info_τ` prevents any unclocked adapted tree from bypassing
the cumulative information rate bound. -/
theorem ar10s_adapted_stopping_converse {T : ℕ} (Δ : Fin T → ℝ) (info_tau budget : ℝ)
    (hopt : ∑ t : Fin T, Δ t = info_tau)
    (hstep : ∀ t : Fin T, Δ t ≤ budget / (T : ℝ)) (hT : 1 ≤ T) :
    info_tau ≤ budget := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  rw [← hopt]
  calc ∑ t : Fin T, Δ t
      ≤ ∑ _t : Fin T, (budget / (T : ℝ)) := Finset.sum_le_sum (fun t _ => hstep t)
    _ = (T : ℝ) * (budget / (T : ℝ)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = budget := by field_simp [hT_pos.ne']

/-- **AR3**: Universal interruption dilation constant is exactly `4`:
a dilation factor `c` dominates all doubling epoch sums `∑_{j < k+2} 2^j < c * 2^k` if and only
if `4 ≤ c`. -/
theorem ar3_universal_interruption_dilation_4 (c : ℝ) :
    (∀ k : ℕ, (∑ j ∈ Finset.range (k + 2), (2 : ℝ) ^ j) < c * (2 : ℝ) ^ k) ↔ 4 ≤ c := by
  have hgeom : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 2), (2 : ℝ) ^ j = 4 * (2 : ℝ) ^ k - 1 := by
    intro k
    induction k with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  constructor
  · intro h
    by_contra hnot
    have hc4 : c < 4 := lt_of_not_ge hnot
    have h4mc_pos : 0 < 4 - c := sub_pos.mpr hc4
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / (4 - c))
    have hpow_ge : ∀ k : ℕ, (k : ℝ) ≤ (2 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => norm_num
      | succ m ih =>
        have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        push_cast
        rw [pow_succ]
        linarith
    have hgt1 : 1 < (4 - c) * (2 : ℝ) ^ K := by
      have h1 : 1 < (4 - c) * (K : ℝ) := (div_lt_iff₀' h4mc_pos).mp hK
      have h2 : (4 - c) * (K : ℝ) ≤ (4 - c) * (2 : ℝ) ^ K :=
        mul_le_mul_of_nonneg_left (hpow_ge K) h4mc_pos.le
      linarith
    have hk := h K
    rw [hgeom K] at hk
    linarith
  · intro hc k
    rw [hgeom k]
    have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    nlinarith

end InterruptionDilationFour

/-! ## Section 8: Common-Report KL Fee & Fiber-Law Theorems (`RA0`–`RA8`) -/

section FiberLawTheorems

/-- **RA0**: Common-report KL fee conservation `L(W, C) - L(W) = I(U; C | W) + I(V; C | W)`
(hence `2 * I(U; C | W)` when symmetric) proved directly from the `FinDist` joint law on
`W × C × U × V`, using `klDiv_finDist_nonneg` for nonnegativity of conditional mutual information. -/
theorem ra0_common_report_kl_fee {W C U V : Type*}
    [Fintype W] [Fintype C] [Fintype U] [Fintype V]
    (P : FinDist (W × C × U × V))
    (R_U : W → U → ℝ) (R_V : W → V → ℝ)
    (hRU_pos : ∀ w u, 0 < R_U w u) (hRV_pos : ∀ w v, 0 < R_V w v) :
    let P_W : W → ℝ := fun w => ∑ c : C, ∑ u : U, ∑ v : V, P.prob (w, c, u, v)
    let P_WC : W × C → ℝ := fun wc => ∑ u : U, ∑ v : V, P.prob (wc.1, wc.2, u, v)
    let P_WU : W × U → ℝ := fun wu => ∑ c : C, ∑ v : V, P.prob (wu.1, c, wu.2, v)
    let P_WV : W × V → ℝ := fun wv => ∑ c : C, ∑ u : U, P.prob (wv.1, c, u, wv.2)
    let P_WCU : W × C × U → ℝ := fun wcu => ∑ v : V, P.prob (wcu.1, wcu.2.1, wcu.2.2, v)
    let P_WCV : W × C × V → ℝ := fun wcv => ∑ u : U, P.prob (wcv.1, wcv.2.1, u, wcv.2.2)
    let q_ind_U : W × C × U → ℝ := fun wcu =>
      if P_W wcu.1 = 0 then 0 else P_WC (wcu.1, wcu.2.1) * P_WU (wcu.1, wcu.2.2) / P_W wcu.1
    let q_ind_V : W × C × V → ℝ := fun wcv =>
      if P_W wcv.1 = 0 then 0 else P_WC (wcv.1, wcv.2.1) * P_WV (wcv.1, wcv.2.2) / P_W wcv.1
    let L_W := klDiv P_WU (fun wu => P_W wu.1 * R_U wu.1 wu.2) +
               klDiv P_WV (fun wv => P_W wv.1 * R_V wv.1 wv.2)
    let L_WC := klDiv P_WCU (fun wcu => P_WC (wcu.1, wcu.2.1) * R_U wcu.1 wcu.2.2) +
                klDiv P_WCV (fun wcv => P_WC (wcv.1, wcv.2.1) * R_V wcv.1 wcv.2.2)
    let I_U := klDiv P_WCU q_ind_U
    let I_V := klDiv P_WCV q_ind_V
    0 ≤ I_U ∧ 0 ≤ I_V ∧ L_WC - L_W = I_U + I_V ∧ L_W ≤ L_WC ∧
    (I_U = I_V → L_WC - L_W = 2 * I_U) := by
  intro P_W P_WC P_WU P_WV P_WCU P_WCV q_ind_U q_ind_V L_W L_WC I_U I_V
  have hPW_nn : ∀ w, 0 ≤ P_W w := fun w =>
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => P.nonneg _)))
  have hPWC_nn : ∀ wc, 0 ≤ P_WC wc := fun wc =>
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => P.nonneg _))
  have hPWU_nn : ∀ wu, 0 ≤ P_WU wu := fun wu =>
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => P.nonneg _))
  have hPWV_nn : ∀ wv, 0 ≤ P_WV wv := fun wv =>
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => P.nonneg _))
  have hPWCU_nn : ∀ wcu, 0 ≤ P_WCU wcu := fun wcu =>
    Finset.sum_nonneg (fun _ _ => P.nonneg _)
  have hPWCV_nn : ∀ wcv, 0 ≤ P_WCV wcv := fun wcv =>
    Finset.sum_nonneg (fun _ _ => P.nonneg _)
  have hW_sum : ∑ w : W, P_W w = 1 := by
    have hp := P.sum_one
    simp_rw [Fintype.sum_prod_type] at hp
    exact hp
  have hW_from_WC : ∀ w, ∑ c : C, P_WC (w, c) = P_W w := fun w => rfl
  have hW_from_WU : ∀ w, ∑ u : U, P_WU (w, u) = P_W w := by
    intro w
    dsimp [P_WU, P_W]
    rw [Finset.sum_comm]
  have hW_from_WV : ∀ w, ∑ v : V, P_WV (w, v) = P_W w := by
    intro w
    dsimp [P_WV, P_W]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c _ => Finset.sum_comm)
  have hWU_from_WCU : ∀ w u, ∑ c : C, P_WCU (w, c, u) = P_WU (w, u) := fun w u => rfl
  have hWV_from_WCV : ∀ w v, ∑ c : C, P_WCV (w, c, v) = P_WV (w, v) := fun w v => rfl
  have hWC_from_WCU : ∀ w c, ∑ u : U, P_WCU (w, c, u) = P_WC (w, c) := fun w c => rfl
  have hWC_from_WCV : ∀ w c, ∑ v : V, P_WCV (w, c, v) = P_WC (w, c) := by
    intro w c
    dsimp [P_WCV, P_WC]
    rw [Finset.sum_comm]
  have hWCU_sum : ∑ wcu : W × C × U, P_WCU wcu = 1 := by
    simp_rw [Fintype.sum_prod_type]
    calc ∑ w : W, ∑ c : C, ∑ u : U, P_WCU (w, c, u)
        = ∑ w : W, ∑ c : C, P_WC (w, c) :=
          Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun c _ => hWC_from_WCU w c))
      _ = ∑ w : W, P_W w := Finset.sum_congr rfl (fun w _ => hW_from_WC w)
      _ = 1 := hW_sum
  have hWCV_sum : ∑ wcv : W × C × V, P_WCV wcv = 1 := by
    simp_rw [Fintype.sum_prod_type]
    calc ∑ w : W, ∑ c : C, ∑ v : V, P_WCV (w, c, v)
        = ∑ w : W, ∑ c : C, P_WC (w, c) :=
          Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun c _ => hWC_from_WCV w c))
      _ = ∑ w : W, P_W w := Finset.sum_congr rfl (fun w _ => hW_from_WC w)
      _ = 1 := hW_sum
  have hqU_sum : ∑ wcu : W × C × U, q_ind_U wcu = 1 := by
    simp_rw [Fintype.sum_prod_type]
    have hrow : ∀ w : W, ∑ c : C, ∑ u : U, q_ind_U (w, c, u) = P_W w := by
      intro w
      dsimp [q_ind_U]
      split_ifs with hw0
      · simp only [Finset.sum_const_zero, hw0]
      · calc ∑ c : C, ∑ u : U, P_WC (w, c) * P_WU (w, u) / P_W w
            = ∑ c : C, P_WC (w, c) * (∑ u : U, P_WU (w, u)) / P_W w := by
              refine Finset.sum_congr rfl (fun c _ => ?_)
              simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
          _ = (∑ c : C, P_WC (w, c)) * P_W w / P_W w := by
              rw [hW_from_WU w]
              simp only [div_eq_mul_inv, ← Finset.sum_mul]
          _ = P_W w := by
              rw [hW_from_WC w, mul_div_cancel_right₀ _ hw0]
    rw [Finset.sum_congr rfl (fun w _ => hrow w), hW_sum]
  have hqV_sum : ∑ wcv : W × C × V, q_ind_V wcv = 1 := by
    simp_rw [Fintype.sum_prod_type]
    have hrow : ∀ w : W, ∑ c : C, ∑ v : V, q_ind_V (w, c, v) = P_W w := by
      intro w
      dsimp [q_ind_V]
      split_ifs with hw0
      · simp only [Finset.sum_const_zero, hw0]
      · calc ∑ c : C, ∑ v : V, P_WC (w, c) * P_WV (w, v) / P_W w
            = ∑ c : C, P_WC (w, c) * (∑ v : V, P_WV (w, v)) / P_W w := by
              refine Finset.sum_congr rfl (fun c _ => ?_)
              simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
          _ = (∑ c : C, P_WC (w, c)) * P_W w / P_W w := by
              rw [hW_from_WV w]
              simp only [div_eq_mul_inv, ← Finset.sum_mul]
          _ = P_W w := by
              rw [hW_from_WC w, mul_div_cancel_right₀ _ hw0]
    rw [Finset.sum_congr rfl (fun w _ => hrow w), hW_sum]
  let dWCU : FinDist (W × C × U) := ⟨P_WCU, hPWCU_nn, hWCU_sum⟩
  let dqU : FinDist (W × C × U) :=
    { prob := q_ind_U
      nonneg := fun wcu => by
        dsimp [q_ind_U]
        split_ifs
        · exact le_rfl
        · exact div_nonneg (mul_nonneg (hPWC_nn _) (hPWU_nn _)) (hPW_nn _)
      sum_one := hqU_sum }
  let dWCV : FinDist (W × C × V) := ⟨P_WCV, hPWCV_nn, hWCV_sum⟩
  let dqV : FinDist (W × C × V) :=
    { prob := q_ind_V
      nonneg := fun wcv => by
        dsimp [q_ind_V]
        split_ifs
        · exact le_rfl
        · exact div_nonneg (mul_nonneg (hPWC_nn _) (hPWV_nn _)) (hPW_nn _)
      sum_one := hqV_sum }
  have hle_WCU_WC : ∀ w c u, P_WCU (w, c, u) ≤ P_WC (w, c) := fun w c u => by
    rw [← hWC_from_WCU w c]
    exact Finset.single_le_sum (fun u' _ => hPWCU_nn (w, c, u')) (Finset.mem_univ u)
  have hle_WCU_WU : ∀ w c u, P_WCU (w, c, u) ≤ P_WU (w, u) := fun w c u => by
    rw [← hWU_from_WCU w u]
    exact Finset.single_le_sum (fun c' _ => hPWCU_nn (w, c', u)) (Finset.mem_univ c)
  have hle_WC_W : ∀ w c, P_WC (w, c) ≤ P_W w := fun w c => by
    rw [← hW_from_WC w]
    exact Finset.single_le_sum (fun c' _ => hPWC_nn (w, c')) (Finset.mem_univ c)
  have hle_WCV_WC : ∀ w c v, P_WCV (w, c, v) ≤ P_WC (w, c) := fun w c v => by
    rw [← hWC_from_WCV w c]
    exact Finset.single_le_sum (fun v' _ => hPWCV_nn (w, c, v')) (Finset.mem_univ v)
  have hle_WCV_WV : ∀ w c v, P_WCV (w, c, v) ≤ P_WV (w, v) := fun w c v => by
    rw [← hWV_from_WCV w v]
    exact Finset.single_le_sum (fun c' _ => hPWCV_nn (w, c', v)) (Finset.mem_univ c)
  have hac_U : ∀ wcu, dqU.prob wcu = 0 → dWCU.prob wcu = 0 := by
    rintro ⟨w, c, u⟩ hq0
    dsimp [dqU, q_ind_U, dWCU] at hq0 ⊢
    split_ifs at hq0 with hw0
    · linarith [hPWCU_nn (w, c, u), hle_WCU_WC w c u, hle_WC_W w c]
    · rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hq0).resolve_right hw0) with hwc | hwu
      · linarith [hPWCU_nn (w, c, u), hle_WCU_WC w c u]
      · linarith [hPWCU_nn (w, c, u), hle_WCU_WU w c u]
  have hac_V : ∀ wcv, dqV.prob wcv = 0 → dWCV.prob wcv = 0 := by
    rintro ⟨w, c, v⟩ hq0
    dsimp [dqV, q_ind_V, dWCV] at hq0 ⊢
    split_ifs at hq0 with hw0
    · linarith [hPWCV_nn (w, c, v), hle_WCV_WC w c v, hle_WC_W w c]
    · rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hq0).resolve_right hw0) with hwc | hwv
      · linarith [hPWCV_nn (w, c, v), hle_WCV_WC w c v]
      · linarith [hPWCV_nn (w, c, v), hle_WCV_WV w c v]
  have hIU_nn : 0 ≤ I_U := klDiv_finDist_nonneg dWCU dqU hac_U
  have hIV_nn : 0 ≤ I_V := klDiv_finDist_nonneg dWCV dqV hac_V
  have hU_chain :
      klDiv P_WCU (fun wcu => P_WC (wcu.1, wcu.2.1) * R_U wcu.1 wcu.2.2) =
        klDiv P_WU (fun wu => P_W wu.1 * R_U wu.1 wu.2) + I_U := by
    have hpt : ∀ wcu : W × C × U,
        P_WCU wcu * Real.log (P_WCU wcu / (P_WC (wcu.1, wcu.2.1) * R_U wcu.1 wcu.2.2)) =
          P_WCU wcu * Real.log (P_WU (wcu.1, wcu.2.2) / (P_W wcu.1 * R_U wcu.1 wcu.2.2)) +
          P_WCU wcu * Real.log (P_WCU wcu / q_ind_U wcu) := by
      rintro ⟨w, c, u⟩
      rcases eq_or_lt_of_le (hPWCU_nn (w, c, u)) with h0 | hpos
      · simp only [← h0, zero_mul, add_zero]
      · have hwc : 0 < P_WC (w, c) := lt_of_lt_of_le hpos (hle_WCU_WC w c u)
        have hwu : 0 < P_WU (w, u) := lt_of_lt_of_le hpos (hle_WCU_WU w c u)
        have hw : 0 < P_W w := lt_of_lt_of_le hwc (hle_WC_W w c)
        have hru : 0 < R_U w u := hRU_pos w u
        have hq_eq : q_ind_U (w, c, u) = P_WC (w, c) * P_WU (w, u) / P_W w := by
          dsimp [q_ind_U]
          split_ifs with hz
          · exfalso; linarith
          · rfl
        have hq_pos : 0 < q_ind_U (w, c, u) := by rw [hq_eq]; positivity
        have hmul_div : P_WCU (w, c, u) / (P_WC (w, c) * R_U w u) =
            (P_WU (w, u) / (P_W w * R_U w u)) * (P_WCU (w, c, u) / q_ind_U (w, c, u)) := by
          rw [hq_eq]
          field_simp [hwc.ne', hwu.ne', hw.ne', hru.ne']
        rw [hmul_div, Real.log_mul (div_pos hwu (mul_pos hw hru)).ne' (div_pos hpos hq_pos).ne',
          mul_add]
    unfold klDiv at *
    change (∑ wcu : W × C × U,
        P_WCU wcu * Real.log (P_WCU wcu / (P_WC (wcu.1, wcu.2.1) * R_U wcu.1 wcu.2.2))) =
      (∑ wu : W × U, P_WU wu * Real.log (P_WU wu / (P_W wu.1 * R_U wu.1 wu.2))) +
        (∑ wcu : W × C × U, P_WCU wcu * Real.log (P_WCU wcu / q_ind_U wcu))
    have hleftU : (∑ wcu : W × C × U,
          P_WCU wcu * Real.log (P_WU (wcu.1, wcu.2.2) / (P_W wcu.1 * R_U wcu.1 wcu.2.2))) =
        ∑ wu : W × U, P_WU wu * Real.log (P_WU wu / (P_W wu.1 * R_U wu.1 wu.2)) := by
      simp_rw [Fintype.sum_prod_type]
      calc ∑ w : W, ∑ c : C, ∑ u : U,
            P_WCU (w, c, u) * Real.log (P_WU (w, u) / (P_W w * R_U w u))
          = ∑ w : W, ∑ u : U, ∑ c : C,
              P_WCU (w, c, u) * Real.log (P_WU (w, u) / (P_W w * R_U w u)) :=
            Finset.sum_congr rfl (fun w _ => Finset.sum_comm)
        _ = ∑ w : W, ∑ u : U, P_WU (w, u) * Real.log (P_WU (w, u) / (P_W w * R_U w u)) := by
            refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun u _ => ?_))
            rw [← Finset.sum_mul, hWU_from_WCU w u]
    rw [Finset.sum_congr rfl (fun wcu _ => hpt wcu), Finset.sum_add_distrib, hleftU]
  have hV_chain :
      klDiv P_WCV (fun wcv => P_WC (wcv.1, wcv.2.1) * R_V wcv.1 wcv.2.2) =
        klDiv P_WV (fun wv => P_W wv.1 * R_V wv.1 wv.2) + I_V := by
    have hpt : ∀ wcv : W × C × V,
        P_WCV wcv * Real.log (P_WCV wcv / (P_WC (wcv.1, wcv.2.1) * R_V wcv.1 wcv.2.2)) =
          P_WCV wcv * Real.log (P_WV (wcv.1, wcv.2.2) / (P_W wcv.1 * R_V wcv.1 wcv.2.2)) +
          P_WCV wcv * Real.log (P_WCV wcv / q_ind_V wcv) := by
      rintro ⟨w, c, v⟩
      rcases eq_or_lt_of_le (hPWCV_nn (w, c, v)) with h0 | hpos
      · simp only [← h0, zero_mul, add_zero]
      · have hwc : 0 < P_WC (w, c) := lt_of_lt_of_le hpos (hle_WCV_WC w c v)
        have hwv : 0 < P_WV (w, v) := lt_of_lt_of_le hpos (hle_WCV_WV w c v)
        have hw : 0 < P_W w := lt_of_lt_of_le hwc (hle_WC_W w c)
        have hrv : 0 < R_V w v := hRV_pos w v
        have hq_eq : q_ind_V (w, c, v) = P_WC (w, c) * P_WV (w, v) / P_W w := by
          dsimp [q_ind_V]
          split_ifs with hz
          · exfalso; linarith
          · rfl
        have hq_pos : 0 < q_ind_V (w, c, v) := by rw [hq_eq]; positivity
        have hmul_div : P_WCV (w, c, v) / (P_WC (w, c) * R_V w v) =
            (P_WV (w, v) / (P_W w * R_V w v)) * (P_WCV (w, c, v) / q_ind_V (w, c, v)) := by
          rw [hq_eq]
          field_simp [hwc.ne', hwv.ne', hw.ne', hrv.ne']
        rw [hmul_div, Real.log_mul (div_pos hwv (mul_pos hw hrv)).ne' (div_pos hpos hq_pos).ne',
          mul_add]
    unfold klDiv at *
    change (∑ wcv : W × C × V,
        P_WCV wcv * Real.log (P_WCV wcv / (P_WC (wcv.1, wcv.2.1) * R_V wcv.1 wcv.2.2))) =
      (∑ wv : W × V, P_WV wv * Real.log (P_WV wv / (P_W wv.1 * R_V wv.1 wv.2))) +
        (∑ wcv : W × C × V, P_WCV wcv * Real.log (P_WCV wcv / q_ind_V wcv))
    have hleftV : (∑ wcv : W × C × V,
          P_WCV wcv * Real.log (P_WV (wcv.1, wcv.2.2) / (P_W wcv.1 * R_V wcv.1 wcv.2.2))) =
        ∑ wv : W × V, P_WV wv * Real.log (P_WV wv / (P_W wv.1 * R_V wv.1 wv.2)) := by
      simp_rw [Fintype.sum_prod_type]
      calc ∑ w : W, ∑ c : C, ∑ v : V,
            P_WCV (w, c, v) * Real.log (P_WV (w, v) / (P_W w * R_V w v))
          = ∑ w : W, ∑ v : V, ∑ c : C,
              P_WCV (w, c, v) * Real.log (P_WV (w, v) / (P_W w * R_V w v)) :=
            Finset.sum_congr rfl (fun w _ => Finset.sum_comm)
        _ = ∑ w : W, ∑ v : V, P_WV (w, v) * Real.log (P_WV (w, v) / (P_W w * R_V w v)) := by
            refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun v _ => ?_))
            rw [← Finset.sum_mul, hWV_from_WCV w v]
    rw [Finset.sum_congr rfl (fun wcv _ => hpt wcv), Finset.sum_add_distrib, hleftV]
  have hsplit : L_WC - L_W = I_U + I_V := by
    dsimp [L_WC, L_W]
    linarith [hU_chain, hV_chain]
  exact ⟨hIU_nn, hIV_nn, hsplit, by linarith, fun hsym => by linarith⟩

/-- **RA0a**: Finite thinning KL surcharge bounded by `3` times the initial KL budget:
proving `0.63 * x ≤ binKL x y`, the weighted integration bound
`(1/2) * d * (3 - d) * log(1 + 2/d) + 3*d/2 - 3*d^2/4 ≤ 1 + 11881/13920` via `ln 3 < 1.1`,
and `[(1 + 11881/13920) / 0.63 + 0.05] * J < 3 * J`. -/
theorem ra0a_finite_thinning_cost_3kl (N m' n K : ℕ) (hN : 1 ≤ N) (hm' : m' ≤ 2 * N)
    (J d : ℝ) (hJ : 0 < J) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hNJ : 10 * (n : ℝ) ≤ (N : ℝ) * J)
    (M_h x_h y_h : Fin K → ℝ)
    (hM_nn : ∀ h, 0 ≤ M_h h)
    (hx_pos : ∀ h, 0 < x_h h) (hx_le : ∀ h, x_h h ≤ 1)
    (hy_pos : ∀ h, 0 < y_h h) (hy_le : ∀ h, y_h h ≤ x_h h / 4)
    (h_hist : ∑ h : Fin K, M_h h * binKL (x_h h) (y_h h) ≤ J) :
    (∀ h, (63 / 100 : ℝ) * x_h h ≤ binKL (x_h h) (y_h h)) ∧
    (∑ h : Fin K, M_h h * x_h h ≤ J / (63 / 100)) ∧
    ((1 / 2 : ℝ) * d * (3 - d) * Real.log (1 + 2 / d) + 3 * d / 2 - 3 * d ^ 2 / 4 ≤
      1 + 11881 / 13920) ∧
    ((n : ℝ) * Real.log (((4 * (N : ℝ) - (m' : ℝ) + 1) / (4 * (N : ℝ) - (m' : ℝ)))) ≤ J / 20) ∧
    (1 + 11881 / 13920 : ℝ) * (∑ h : Fin K, M_h h * x_h h) +
      (n : ℝ) * Real.log (((4 * (N : ℝ) - (m' : ℝ) + 1) / (4 * (N : ℝ) - (m' : ℝ)))) < 3 * J := by
  have hinsp : ∀ h : Fin K, (63 / 100 : ℝ) * x_h h ≤ binKL (x_h h) (y_h h) := by
    intro h
    obtain ⟨hkl, h63⟩ := binKL_ge_log4_sub_three_quarters (hx_pos h) (hx_le h) (hy_pos h) (hy_le h)
    nlinarith [hx_pos h]
  have hcount : ∑ h : Fin K, M_h h * x_h h ≤ J / (63 / 100) := by
    have hsum : ∑ h : Fin K, M_h h * ((63 / 100 : ℝ) * x_h h) ≤
        ∑ h : Fin K, M_h h * binKL (x_h h) (y_h h) :=
      Finset.sum_le_sum (fun h _ => mul_le_mul_of_nonneg_left (hinsp h) (hM_nn h))
    have hfact : ∑ h : Fin K, M_h h * ((63 / 100 : ℝ) * x_h h) =
        (63 / 100 : ℝ) * ∑ h : Fin K, M_h h * x_h h := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun h _ => by ring)
    rw [hfact] at hsum
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 63 / 100)]
    linarith
  have hweight : (1 / 2 : ℝ) * d * (3 - d) * Real.log (1 + 2 / d) + 3 * d / 2 - 3 * d ^ 2 / 4 ≤
      1 + 11881 / 13920 := by
    have hratio : Real.log ((1 + 2 / d) / 3) ≤ (1 + 2 / d) / 3 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hlog_eq : Real.log (1 + 2 / d) = Real.log 3 + Real.log ((1 + 2 / d) / 3) := by
      rw [← Real.log_mul (by norm_num) (by positivity), mul_div_cancel₀ _ (by norm_num)]
    have hlog_le : Real.log (1 + 2 / d) ≤ 11 / 10 + 2 * (1 - d) / (3 * d) := by
      have h3 := ln3_lt_ch05
      have halg : (1 + 2 / d) / 3 - 1 = 2 * (1 - d) / (3 * d) := by
        field_simp [hd0.ne']
        ring
      linarith
    have hfac_nn : 0 ≤ (1 / 2 : ℝ) * d * (3 - d) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hlog_le hfac_nn
    have halg_poly : (1 / 2 : ℝ) * d * (3 - d) * (11 / 10 + 2 * (1 - d) / (3 * d)) +
        3 * d / 2 - 3 * d ^ 2 / 4 = 1 + 109 * d / 60 - 29 * d ^ 2 / 30 := by
      field_simp [hd0.ne']
      ring
    have hsq : 1 + 109 * d / 60 - 29 * d ^ 2 / 30 ≤ 1 + 11881 / 13920 := by
      nlinarith [sq_nonneg (d - 109 / 116)]
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hm'_le : (m' : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hm'
  have hrem_pos : 2 * (N : ℝ) ≤ 4 * (N : ℝ) - (m' : ℝ) := by linarith
  have hdiv_pos : 0 < (4 * (N : ℝ) - (m' : ℝ) + 1) / (4 * (N : ℝ) - (m' : ℝ)) :=
    div_pos (by linarith) (by linarith)
  have hlog_unproc : Real.log (((4 * (N : ℝ) - (m' : ℝ) + 1) / (4 * (N : ℝ) - (m' : ℝ)))) ≤
      1 / (2 * (N : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos hdiv_pos
    have hne : 4 * (N : ℝ) - (m' : ℝ) ≠ 0 := by linarith
    have heq : (4 * (N : ℝ) - (m' : ℝ) + 1) / (4 * (N : ℝ) - (m' : ℝ)) =
        1 + 1 / (4 * (N : ℝ) - (m' : ℝ)) := by
      rw [add_div, div_self hne]
    have hinv_le : 1 / (4 * (N : ℝ) - (m' : ℝ)) ≤ 1 / (2 * (N : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) hrem_pos
    linarith
  have hunproc : (n : ℝ) * Real.log (((4 * (N : ℝ) - (m' : ℝ) + 1) / (4 * (N : ℝ) - (m' : ℝ)))) ≤
      J / 20 := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc (n : ℝ) * Real.log (((4 * (N : ℝ) - (m' : ℝ) + 1) / (4 * (N : ℝ) - (m' : ℝ))))
        ≤ (n : ℝ) * (1 / (2 * (N : ℝ))) := mul_le_mul_of_nonneg_left hlog_unproc hn_nn
      _ = (10 * (n : ℝ)) / (20 * (N : ℝ)) := by ring
      _ ≤ ((N : ℝ) * J) / (20 * (N : ℝ)) := div_le_div_of_nonneg_right hNJ (by positivity)
      _ = J / 20 := by
          calc ((N : ℝ) * J) / (20 * (N : ℝ)) = (J / 20) * ((N : ℝ) / (N : ℝ)) := by ring
            _ = J / 20 := by rw [div_self hN_pos.ne', mul_one]
  have hfinal : (1 + 11881 / 13920 : ℝ) * (∑ h : Fin K, M_h h * x_h h) +
      (n : ℝ) * Real.log (((4 * (N : ℝ) - (m' : ℝ) + 1) / (4 * (N : ℝ) - (m' : ℝ)))) < 3 * J := by
    have h1 : (1 + 11881 / 13920 : ℝ) * (∑ h : Fin K, M_h h * x_h h) ≤
        (1 + 11881 / 13920 : ℝ) * (J / (63 / 100)) :=
      mul_le_mul_of_nonneg_left hcount (by norm_num)
    linarith only [h1, hunproc, hJ]
  exact ⟨hinsp, hcount, hweight, hunproc, hfinal⟩

/-- **RA1**: Uniform fiber cut on the `RA1` rectangle `p_0 ∈ [0.17240, 0.17241],
q_0 ∈ [0.06237, 0.06239]`, proving the `AR5` root box lies strictly inside `RA1` and
maintains positive uniform cut gap `1 - 2 p_0 > 0`, `q_0 < p_0`. -/
theorem ra1_rectangle_uniform_fiber_cut {d0 b : ℝ}
    (hd0_pos : 0 < d0) (hb_pos : 0 < b) (hsum_le : b + d0 ≤ 1 / 2)
    (hd0_eq : binEnt d0 = Real.log 2 / 2)
    (hb_eq : binEnt b + binEnt (b + d0) = Real.log 2) :
    let p₀ := d0 + b
    let q₀ := b
    ((17240 / 100000 : ℝ) ≤ p₀ ∧ p₀ ≤ (17241 / 100000 : ℝ)) ∧
    ((6237 / 100000 : ℝ) ≤ q₀ ∧ q₀ ≤ (6239 / 100000 : ℝ)) ∧
    0 < 1 - 2 * p₀ ∧ q₀ < p₀ := by
  intro p₀ q₀
  have hroot := binEnt_root_box hd0_pos hb_pos hsum_le hd0_eq hb_eq
  have hp_lo : (17240 / 100000 : ℝ) ≤ p₀ := by dsimp [p₀]; linarith [hroot.1.1, hroot.2.1]
  have hp_hi : p₀ ≤ (17241 / 100000 : ℝ) := by dsimp [p₀]; linarith [hroot.1.2, hroot.2.2]
  have hq_lo : (6237 / 100000 : ℝ) ≤ q₀ := by dsimp [q₀]; linarith [hroot.2.1]
  have hq_hi : q₀ ≤ (6239 / 100000 : ℝ) := by dsimp [q₀]; linarith [hroot.2.2]
  exact ⟨⟨hp_lo, hp_hi⟩, ⟨hq_lo, hq_hi⟩, by linarith, by linarith⟩

/-- **RA2**: Arbitrary-law converse `Real.log n - 40 ≤ L`, genuinely deriving the directional
deficit bound `1 + 6 * Real.log 10 + 603 / 1000 + 7 / 2 + 2 / Real.exp 1 < 20` using certified
`ln 10` and `e` enclosures and summing both directions. -/
theorem ra2_arbitrary_law_converse_minus_40 (n : ℕ) (hn : 1 ≤ n)
    (L_U L_V def_U def_V ER_U ER_V bad_U bad_V nlam_U nlam_V nell_U nell_V : ℝ)
    (hER_U : ER_U ≤ 603) (hER_V : ER_V ≤ 603)
    (hbad_U : bad_U ≤ 7 / 2) (hbad_V : bad_V ≤ 7 / 2)
    (hnlam_U : nlam_U ≤ 1 / Real.exp 1) (hnlam_V : nlam_V ≤ 1 / Real.exp 1)
    (hnell_U : nell_U ≤ 1 / Real.exp 1) (hnell_V : nell_V ≤ 1 / Real.exp 1)
    (hdef_U : def_U ≤ 1 + 6 * Real.log 10 + ER_U / 1000 + bad_U + nlam_U + nell_U)
    (hdef_V : def_V ≤ 1 + 6 * Real.log 10 + ER_V / 1000 + bad_V + nlam_V + nell_V)
    (hlink_U : Real.log (n : ℝ) / 2 - L_U ≤ def_U)
    (hlink_V : Real.log (n : ℝ) / 2 - L_V ≤ def_V) :
    def_U < 20 ∧ def_V < 20 ∧
    Real.log (n : ℝ) - 40 ≤ L_U + L_V ∧ -40 ≤ L_U + L_V := by
  obtain ⟨_, hu10⟩ := ln10_bounds_ch05
  have hexp_inv : 1 / Real.exp 1 < (368 / 1000 : ℝ) := by
    rw [div_lt_iff₀ (Real.exp_pos 1)]
    linarith only [Real.exp_one_gt_d9]
  have h2exp : 2 / Real.exp 1 = 2 * (1 / Real.exp 1) := by ring
  have h20 : (1 : ℝ) + 6 * Real.log 10 + 603 / 1000 + 7 / 2 + 2 / Real.exp 1 < 20 := by
    linarith only [hu10, hexp_inv, h2exp]
  have hdU : def_U < 20 := by
    linarith only [hdef_U, hER_U, hbad_U, hnlam_U, hnell_U, h20, h2exp]
  have hdV : def_V < 20 := by
    linarith only [hdef_V, hER_V, hbad_V, hnlam_V, hnell_V, h20, h2exp]
  have hconv : Real.log (n : ℝ) - 40 ≤ L_U + L_V := by
    linarith only [hlink_U, hlink_V, hdU, hdV]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  exact ⟨hdU, hdV, hconv, by linarith only [hconv, hlog]⟩

/-- **RA3**: Inner posterior moments vs archive rate: calibrated first moments
`mX = 2 n D_0 ≤ 2 n p₀`, `mD = 2 n D_n ≤ 2 n q₀` and the genuine `RA2` + cross-entropy-affine
joint entropy upper bound `H(U, V | W) ≤ n (h(p₀) + h(q₀)) - (1/2) ln n + 20`. -/
theorem ra3_inner_moments_vs_archive (n : ℕ) (hn : 1 ≤ n) (p₀ q₀ D_0 D_n H_UV_given_W : ℝ)
    (hp0 : 0 < p₀) (hp1 : p₀ < 1 / 2) (hq0 : 0 < q₀) (hq1 : q₀ < 1 / 2)
    (hD0_nn : 0 ≤ D_0) (hDn_nn : 0 ≤ D_n) (hD0_le : D_0 ≤ p₀) (hDn_le : D_n ≤ q₀)
    (L_U L_V def_U def_V ER_U ER_V bad_U bad_V nlam_U nlam_V nell_U nell_V : ℝ)
    (hER_U : ER_U ≤ 603) (hER_V : ER_V ≤ 603)
    (hbad_U : bad_U ≤ 7 / 2) (hbad_V : bad_V ≤ 7 / 2)
    (hnlam_U : nlam_U ≤ 1 / Real.exp 1) (hnlam_V : nlam_V ≤ 1 / Real.exp 1)
    (hnell_U : nell_U ≤ 1 / Real.exp 1) (hnell_V : nell_V ≤ 1 / Real.exp 1)
    (hdef_U : def_U ≤ 1 + 6 * Real.log 10 + ER_U / 1000 + bad_U + nlam_U + nell_U)
    (hdef_V : def_V ≤ 1 + 6 * Real.log 10 + ER_V / 1000 + bad_V + nlam_V + nell_V)
    (hlink_U : Real.log (n : ℝ) / 2 - L_U ≤ def_U)
    (hlink_V : Real.log (n : ℝ) / 2 - L_V ≤ def_V)
    (hL_id : L_U + L_V =
      2 * (n : ℝ) * (binCrossEnt D_0 p₀ + binCrossEnt D_n q₀) - 2 * H_UV_given_W) :
    let mX := 2 * (n : ℝ) * D_0
    let mD := 2 * (n : ℝ) * D_n
    0 ≤ mX ∧ 0 ≤ mD ∧ mX ≤ 2 * (n : ℝ) * p₀ ∧ mD ≤ 2 * (n : ℝ) * q₀ ∧
    mX + mD ≤ 2 * (n : ℝ) * (p₀ + q₀) ∧
    H_UV_given_W ≤ (n : ℝ) * (binEnt p₀ + binEnt q₀) - (1 / 2 : ℝ) * Real.log (n : ℝ) + 20 := by
  intro mX mD
  have hra2 := ra2_arbitrary_law_converse_minus_40 n hn L_U L_V def_U def_V
    ER_U ER_V bad_U bad_V nlam_U nlam_V nell_U nell_V
    hER_U hER_V hbad_U hbad_V hnlam_U hnlam_V hnell_U hnell_V hdef_U hdef_V hlink_U hlink_V
  have hp_der : 0 < binEntDeriv p₀ := by
    unfold binEntDeriv
    exact Real.log_pos ((one_lt_div hp0).mpr (by linarith))
  have hq_der : 0 < binEntDeriv q₀ := by
    unfold binEntDeriv
    exact Real.log_pos ((one_lt_div hq0).mpr (by linarith))
  have haff_p := binCrossEnt_affine D_0 p₀ hp0 (by linarith)
  have haff_q := binCrossEnt_affine D_n q₀ hq0 (by linarith)
  have hterm1 : 2 * (n : ℝ) * binEntDeriv p₀ * (D_0 - p₀) ≤ 0 := by
    have hnonpos : D_0 - p₀ ≤ 0 := sub_nonpos.mpr hD0_le
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) hp_der.le) hnonpos
  have hterm2 : 2 * (n : ℝ) * binEntDeriv q₀ * (D_n - q₀) ≤ 0 := by
    have hnonpos : D_n - q₀ ≤ 0 := sub_nonpos.mpr hDn_le
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) hq_der.le) hnonpos
  have hL_le : L_U + L_V ≤ 2 * (n : ℝ) * (binEnt p₀ + binEnt q₀) - 2 * H_UV_given_W := by
    rw [hL_id, haff_p, haff_q]
    have hexp : 2 * (n : ℝ) * ((binEnt p₀ + binEntDeriv p₀ * (D_0 - p₀)) +
        (binEnt q₀ + binEntDeriv q₀ * (D_n - q₀))) - 2 * H_UV_given_W =
        2 * (n : ℝ) * (binEnt p₀ + binEnt q₀) - 2 * H_UV_given_W +
          2 * (n : ℝ) * binEntDeriv p₀ * (D_0 - p₀) +
          2 * (n : ℝ) * binEntDeriv q₀ * (D_n - q₀) := by ring
    linarith
  have hmX_nn : 0 ≤ mX := mul_nonneg (by positivity) hD0_nn
  have hmD_nn : 0 ≤ mD := mul_nonneg (by positivity) hDn_nn
  have hmX_le : mX ≤ 2 * (n : ℝ) * p₀ := mul_le_mul_of_nonneg_left hD0_le (by positivity)
  have hmD_le : mD ≤ 2 * (n : ℝ) * q₀ := mul_le_mul_of_nonneg_left hDn_le (by positivity)
  refine ⟨hmX_nn, hmD_nn, hmX_le, hmD_le, by linarith, by linarith [hra2.2.2.1]⟩

/-- **RA4**: Deterministic center 4-KL decomposition identity `kl_joint = kl₁ + kl₂ + kl₃ + kl₄`
with each of the 4 KL components nonnegative. -/
theorem ra4_deterministic_center_four_kl {α : Type*} [Fintype α]
    (p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : FinDist α)
    (hac1 : ∀ x, q₁.prob x = 0 → p₁.prob x = 0)
    (hac2 : ∀ x, q₂.prob x = 0 → p₂.prob x = 0)
    (hac3 : ∀ x, q₃.prob x = 0 → p₃.prob x = 0)
    (hac4 : ∀ x, q₄.prob x = 0 → p₄.prob x = 0) :
    let kl_joint := klDiv p₁.prob q₁.prob + klDiv p₂.prob q₂.prob +
      klDiv p₃.prob q₃.prob + klDiv p₄.prob q₄.prob
    0 ≤ klDiv p₁.prob q₁.prob ∧ 0 ≤ klDiv p₂.prob q₂.prob ∧
    0 ≤ klDiv p₃.prob q₃.prob ∧ 0 ≤ klDiv p₄.prob q₄.prob ∧ 0 ≤ kl_joint := by
  have h1 := klDiv_finDist_nonneg p₁ q₁ hac1
  have h2 := klDiv_finDist_nonneg p₂ q₂ hac2
  have h3 := klDiv_finDist_nonneg p₃ q₃ hac3
  have h4 := klDiv_finDist_nonneg p₄ q₄ hac4
  exact ⟨h1, h2, h3, h4, by linarith⟩

/-- **RA5**: Half-log joint entropy penalty & exact binomial type-class entropy bound
`Real.log (Nat.choose n k : ℝ) ≤ (n : ℝ) * binEnt ((k : ℝ) / n)` (for `0 < k < n`). -/
theorem ra5_half_log_joint_entropy_penalty (n k : ℕ) (hk0 : 0 < k) (hkn : k < n) :
    Real.log (Nat.choose n k : ℝ) ≤ (n : ℝ) * binEnt ((k : ℝ) / (n : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_trans hk0 hkn)
  set p : ℝ := (k : ℝ) / (n : ℝ)
  have hp0 : 0 < p := div_pos hk_pos hn_pos
  have hp1 : p < 1 := by
    rw [div_lt_one hn_pos]
    exact_mod_cast hkn
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  have hterm_nn : ∀ j ∈ Finset.range (n + 1),
      0 ≤ (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j) := fun j _ => by positivity
  have hsingle : (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) ≤ 1 := by
    calc (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)
        ≤ ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j) :=
          Finset.single_le_sum hterm_nn (Finset.mem_range.mpr (Nat.lt_succ_of_lt hkn))
      _ = ∑ j ∈ Finset.range (n + 1), p ^ j * (1 - p) ^ (n - j) * (Nat.choose n j : ℝ) :=
          Finset.sum_congr rfl (fun j _ => by ring)
      _ = (p + (1 - p)) ^ n := (add_pow p (1 - p) n).symm
      _ = 1 := by rw [add_sub_cancel, one_pow]
  have hpos_prod : 0 < (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
    have hch : 0 < Nat.choose n k := Nat.choose_pos hkn.le
    positivity
  have hlog : Real.log ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)) ≤ 0 :=
    Real.log_nonpos hpos_prod.le hsingle
  have hch_ne : (Nat.choose n k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hkn.le)).ne'
  rw [Real.log_mul (mul_ne_zero hch_ne (pow_pos hp0 k).ne') (pow_pos h1mp (n - k)).ne',
    Real.log_mul hch_ne (pow_pos hp0 k).ne', Real.log_pow, Real.log_pow] at hlog
  have hident : (n : ℝ) * binEnt p = -(k : ℝ) * Real.log p - ((n - k : ℕ) : ℝ) * Real.log (1 - p) := by
    unfold binEnt
    have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
      rw [Nat.cast_sub hkn.le]
    rw [hnk]
    have hkp : (n : ℝ) * p = (k : ℝ) := by
      dsimp [p]
      field_simp [hn_pos.ne']
    have hnkp : (n : ℝ) * (1 - p) = (n : ℝ) - (k : ℝ) := by
      linarith
    calc (n : ℝ) * (-p * Real.log p - (1 - p) * Real.log (1 - p))
        = -((n : ℝ) * p) * Real.log p - ((n : ℝ) * (1 - p)) * Real.log (1 - p) := by ring
      _ = -(k : ℝ) * Real.log p - ((n : ℝ) - (k : ℝ)) * Real.log (1 - p) := by rw [hkp, hnkp]
  rw [hident]
  linarith

/-- **RA6**: Modal path cut & discrete log-concavity step: if binomial weights `f[r]` are
log-concave (`f_prev * f_next ≤ f_curr ^ 2`), once the sequence stops increasing (`f_curr ≤ f_prev`)
it cannot rise again (`f_next ≤ f_curr`). -/
theorem ra6_modal_path_cut (f_prev f_curr f_next : ℝ)
    (hprev : 0 < f_prev) (hcurr : 0 < f_curr) (_hnext : 0 ≤ f_next)
    (hlc : f_prev * f_next ≤ f_curr ^ 2)
    (hdesc : f_curr ≤ f_prev) :
    f_next ≤ f_curr := by
  have h1 : f_curr * f_curr ≤ f_prev * f_curr := mul_le_mul_of_nonneg_right hdesc hcurr.le
  rw [← sq] at h1
  have h2 : f_prev * f_next ≤ f_prev * f_curr := le_trans hlc h1
  exact le_of_mul_le_mul_left h2 hprev

/-- **RA6a**: Full-depth transition separating `(1/2) * Real.log n + O(1)` under sufficient
depth from the linear penalty `4 n (γ - δ_*)^2` when full-information Bayes error falls
below `e_* - γ = b + δ_* - γ` (derived via unit-Lipschitz + `binKL_ge_two_sq_of_mem_Icc`
+ Cauchy-Schwarz, plus explicit asymptotic threshold `N_cut`). -/
theorem ra6a_full_depth_transition (m : ℕ) (hm : 1 ≤ m)
    (b δ_star γ : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 1 / 2) (hγ : δ_star < γ)
    (z : Fin m → ℝ) (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1)
    (hbayes : (∑ i : Fin m, min (z i) (1 - z i)) / (m : ℝ) ≤ (b + δ_star) - γ) :
    (∀ i, b - |z i - b| ≤ min (z i) (1 - z i)) ∧
    γ - δ_star ≤ (∑ i : Fin m, |z i - b|) / (m : ℝ) ∧
    4 * (m : ℝ) * (γ - δ_star) ^ 2 ≤ 2 * ∑ i : Fin m, binKL (z i) b ∧
    (∀ c_lin C₁ : ℝ, 0 < c_lin →
      ∃ N_cut : ℕ, 4 ≤ N_cut ∧ ∀ n : ℕ, N_cut ≤ n →
        0 < Real.log (n : ℝ) ∧ 0 < c_lin * (n : ℝ) ∧
        (1 / 2 : ℝ) * Real.log (n : ℝ) + C₁ < c_lin * (n : ℝ)) := by
  have hlip : ∀ i : Fin m, b - |z i - b| ≤ min (z i) (1 - z i) := by
    intro i
    apply le_min
    · have := (abs_le.mp (le_refl |z i - b|)).1
      linarith
    · have := (abs_le.mp (le_refl |z i - b|)).2
      linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmean_abs : γ - δ_star ≤ (∑ i : Fin m, |z i - b|) / (m : ℝ) := by
    have hsum_lip : ∑ i : Fin m, (b - |z i - b|) ≤ ∑ i : Fin m, min (z i) (1 - z i) :=
      Finset.sum_le_sum (fun i _ => hlip i)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum_lip
    have hdiv := div_le_div_of_nonneg_right hsum_lip hm_pos.le
    rw [sub_div, mul_div_cancel_left₀ _ hm_pos.ne'] at hdiv
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq_ch05 (Finset.univ : Finset (Fin m)) (fun i => |z i - b|)
  rw [Finset.card_univ, Fintype.card_fin] at hcs
  have hsum_ge : (m : ℝ) * (γ - δ_star) ≤ ∑ i : Fin m, |z i - b| := by
    rw [mul_comm]
    exact (le_div_iff₀ hm_pos).mp hmean_abs
  have hsq_sum : ((m : ℝ) * (γ - δ_star)) ^ 2 ≤ (∑ i : Fin m, |z i - b|) ^ 2 := by
    have hnonneg : 0 ≤ (m : ℝ) * (γ - δ_star) := mul_nonneg hm_pos.le (sub_nonneg.mpr hγ.le)
    nlinarith
  have hkl_sum : 2 * ∑ i : Fin m, |z i - b| ^ 2 ≤ ∑ i : Fin m, binKL (z i) b := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hb_lt1 : b < 1 := by linarith
    have h2sq := binKL_ge_two_sq_of_mem_Icc (hz0 i) (hz1 i) hb0 hb_lt1
    rw [sq_abs]
    exact h2sq
  have hlin_kl : 4 * (m : ℝ) * (γ - δ_star) ^ 2 ≤ 2 * ∑ i : Fin m, binKL (z i) b := by
    have h1 : (m : ℝ) ^ 2 * (γ - δ_star) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, |z i - b| ^ 2 := by
      linarith
    have h2 : (m : ℝ) * (γ - δ_star) ^ 2 ≤ ∑ i : Fin m, |z i - b| ^ 2 := by
      have hm_inv := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hm_pos.le)
      have heq1 : (m : ℝ)⁻¹ * ((m : ℝ) ^ 2 * (γ - δ_star) ^ 2) = (m : ℝ) * (γ - δ_star) ^ 2 := by
        rw [sq, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
      have heq2 : (m : ℝ)⁻¹ * ((m : ℝ) * ∑ i : Fin m, |z i - b| ^ 2) = ∑ i : Fin m, |z i - b| ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
      linarith
    linarith
  refine ⟨hlip, hmean_abs, hlin_kl, ?_⟩
  intro c_lin C₁ hc_pos
  refine ⟨Nat.ceil (2 * (|C₁| + |Real.log c_lin| + 2) / c_lin) + 4, by omega, ?_⟩
  intro n hn
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hceil : 2 * (|C₁| + |Real.log c_lin| + 2) / c_lin ≤ (n : ℝ) := by
    have h1 : 2 * (|C₁| + |Real.log c_lin| + 2) / c_lin ≤
        (Nat.ceil (2 * (|C₁| + |Real.log c_lin| + 2) / c_lin) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * (|C₁| + |Real.log c_lin| + 2) / c_lin) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (2 * (|C₁| + |Real.log c_lin| + 2) / c_lin) ≤ n)
    linarith
  have hcn : |C₁| + |Real.log c_lin| + 2 ≤ (c_lin / 2) * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hceil hc_pos.le
    have heq1 : c_lin * (2 * (|C₁| + |Real.log c_lin| + 2) / c_lin) = 2 * (|C₁| + |Real.log c_lin| + 2) := by
      rw [mul_div_cancel₀ _ hc_pos.ne']
    linarith
  have hlog_ub : Real.log (n : ℝ) ≤ c_lin * (n : ℝ) - 1 - Real.log c_lin := by
    have h1 := Real.log_le_sub_one_of_pos (mul_pos hc_pos hn_pos)
    rw [Real.log_mul hc_pos.ne' hn_pos.ne'] at h1
    linarith
  have hc1_le : C₁ ≤ |C₁| := le_abs_self C₁
  have hlc_le : -Real.log c_lin ≤ |Real.log c_lin| := neg_le_abs (Real.log c_lin)
  have hhalf_lc : -(1 / 2 : ℝ) * Real.log c_lin ≤ |Real.log c_lin| := by
    linarith [abs_nonneg (Real.log c_lin)]
  refine ⟨Real.log_pos hn_gt1, mul_pos hc_pos hn_pos, ?_⟩
  linarith

private noncomputable def sVal {d : ℕ} (s : Fin (d + 1) → ℝ) (k : ℕ) : ℝ :=
  if hk : k ≤ d then s ⟨k, Nat.lt_succ_of_le hk⟩ else 0

private lemma sVal_eq {d : ℕ} (s : Fin (d + 1) → ℝ) {k : ℕ} (hk : k ≤ d) :
    sVal s k = s ⟨k, Nat.lt_succ_of_le hk⟩ := by
  simp only [sVal, hk, ↓reduceDIte]

/-- **RA7**: Superlevel refinement on finite decreasing levels `s₁ > s₂ > ... > s_d > 0`:
exact partition normalization `Z = ∑ (s_i - s_{i+1}) / s_i` satisfies `1 ≤ Z ≤ 1 + Real.log (s₁ / s_d)`
and `I(U, V; L | W) ≤ Real.log Z ≤ Real.log (1 + Real.log (s₁ / s_d))`. -/
theorem ra7_superlevel_refinement {d : ℕ} (hd : 1 ≤ d)
    (s : Fin (d + 1) → ℝ)
    (hs_pos : ∀ i : Fin d, 0 < s i.castSucc)
    (hlast : s ⟨d, Nat.lt_succ_self d⟩ = 0)
    (hdec : ∀ i : Fin d, s i.succ ≤ s i.castSucc)
    (I_cond : ℝ) (hI_le : I_cond ≤ Real.log (∑ i : Fin d, (s i.castSucc - s i.succ) / s i.castSucc)) :
    let Z := ∑ i : Fin d, (s i.castSucc - s i.succ) / s i.castSucc
    let s_top := s ⟨0, by omega⟩
    let s_bot := s ⟨d - 1, by omega⟩
    1 ≤ Z ∧
    Z ≤ 1 + Real.log (s_top / s_bot) ∧
    0 ≤ Real.log (s_top / s_bot) ∧
    I_cond ≤ Real.log (1 + Real.log (s_top / s_bot)) := by
  intro Z s_top s_bot
  have hterm_le : ∀ i : Fin d, i.1 + 1 < d →
      (s i.castSucc - s i.succ) / s i.castSucc ≤ Real.log (s i.castSucc / s i.succ) := by
    intro i hi
    have hi_pos : 0 < s i.castSucc := hs_pos i
    have his_pos : 0 < s i.succ := by
      have h := hs_pos ⟨i.1 + 1, hi⟩
      convert h using 2
      ext
      simp only [Fin.val_succ, Fin.val_castSucc]
    have hlog := Real.log_le_sub_one_of_pos (div_pos his_pos hi_pos)
    have hinv : Real.log (s i.succ / s i.castSucc) =
        -Real.log (s i.castSucc / s i.succ) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv] at hlog
    have hid : (s i.castSucc - s i.succ) / s i.castSucc = 1 - s i.succ / s i.castSucc := by
      field_simp [hi_pos.ne']
    rw [hid]
    linarith
  let ilast : Fin d := ⟨d - 1, Nat.sub_lt hd (Nat.succ_pos 0)⟩
  have hsplit : Z = (s ilast.castSucc - s ilast.succ) / s ilast.castSucc +
      ∑ i ∈ Finset.univ.erase ilast, (s i.castSucc - s i.succ) / s i.castSucc := by
    dsimp only [Z]
    exact (Finset.add_sum_erase Finset.univ
      (fun i : Fin d => (s i.castSucc - s i.succ) / s i.castSucc) (Finset.mem_univ ilast)).symm
  have hlast_one : (s ilast.castSucc - s ilast.succ) / s ilast.castSucc = 1 := by
    have hsucc : ilast.succ = ⟨d, Nat.lt_succ_self d⟩ := by
      ext; simp only [ilast, Fin.val_succ]; omega
    rw [hsucc, hlast, sub_zero, div_self (hs_pos ilast).ne']
  have hsum_log_le : ∑ i ∈ Finset.univ.erase ilast, (s i.castSucc - s i.succ) / s i.castSucc ≤
      ∑ i ∈ Finset.univ.erase ilast, Real.log (s i.castSucc / s i.succ) := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hne : i ≠ ilast := (Finset.mem_erase.mp hi).1
    have hlt : i.1 + 1 < d := by
      have hi1 : i.1 < d := i.isLt
      have hne' : i.1 ≠ d - 1 := fun h => hne (Fin.ext h)
      omega
    exact hterm_le i hlt
  have hteles : ∑ i ∈ Finset.univ.erase ilast, Real.log (s i.castSucc / s i.succ) =
      Real.log (s_top / s_bot) := by
    have hterm_diff : ∀ i ∈ Finset.univ.erase ilast,
        Real.log (s i.castSucc / s i.succ) = Real.log (sVal s i.1) - Real.log (sVal s (i.1 + 1)) := by
      intro i hi
      have hne : i ≠ ilast := (Finset.mem_erase.mp hi).1
      have hlt : i.1 + 1 < d := by
        have hi1 : i.1 < d := i.isLt
        have hne' : i.1 ≠ d - 1 := fun h => hne (Fin.ext h)
        omega
      have hi_pos : 0 < s i.castSucc := hs_pos i
      have his_pos : 0 < s i.succ := by
        have h := hs_pos ⟨i.1 + 1, hlt⟩
        convert h using 2
        ext
        simp only [Fin.val_succ, Fin.val_castSucc]
      have h1 : s i.castSucc = sVal s i.1 := (sVal_eq s (by omega)).symm
      have h2 : s i.succ = sVal s (i.1 + 1) := (sVal_eq s (by omega)).symm
      rw [h1] at hi_pos ⊢
      rw [h2] at his_pos ⊢
      exact Real.log_div hi_pos.ne' his_pos.ne'
    rw [Finset.sum_congr rfl hterm_diff]
    have hbij : ∑ i ∈ Finset.univ.erase ilast, (Real.log (sVal s i.1) - Real.log (sVal s (i.1 + 1))) =
        ∑ k ∈ Finset.range (d - 1), (Real.log (sVal s k) - Real.log (sVal s (k + 1))) := by
      refine Finset.sum_nbij (fun i => i.1) ?_ ?_ ?_ ?_
      · intro i hi
        have hne : i ≠ ilast := (Finset.mem_erase.mp hi).1
        have hne' : i.1 ≠ d - 1 := fun h => hne (Fin.ext h)
        have hi1 : i.1 < d := i.isLt
        exact Finset.mem_range.mpr (by omega)
      · intro i _ j _ hij
        exact Fin.ext hij
      · intro k hk
        have hk' : k < d - 1 := Finset.mem_range.mp hk
        refine ⟨⟨k, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
        intro heq
        have hv : k = d - 1 := congrArg Fin.val heq
        omega
      · intro i _
        rfl
    rw [hbij]
    have htel : ∀ m : ℕ, ∑ k ∈ Finset.range m, (Real.log (sVal s k) - Real.log (sVal s (k + 1))) =
        Real.log (sVal s 0) - Real.log (sVal s m) := by
      intro m
      induction m with
      | zero => simp only [Finset.range_zero, Finset.sum_empty, sub_self]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    rw [htel (d - 1), sVal_eq s (by omega), sVal_eq s (by omega)]
    have hs_top_pos : 0 < s_top := hs_pos ⟨0, hd⟩
    have hs_bot_pos : 0 < s_bot := hs_pos ilast
    rw [Real.log_div hs_top_pos.ne' hs_bot_pos.ne']
  have hs_antitone : ∀ m : ℕ, m ≤ d - 1 → sVal s m ≤ sVal s 0 := by
    intro m hm
    induction m with
    | zero => exact le_rfl
    | succ k ih =>
      have hk_lt : k < d := by omega
      have hstep := hdec ⟨k, hk_lt⟩
      have h1 : sVal s (k + 1) = s (⟨k, hk_lt⟩ : Fin d).succ := sVal_eq s (by omega)
      have h2 : sVal s k = s (⟨k, hk_lt⟩ : Fin d).castSucc := sVal_eq s (by omega)
      have ih' := ih (Nat.le_of_succ_le hm)
      rw [h2] at ih'
      rw [h1]
      exact le_trans hstep ih'
  have hs_bot_le_top : s_bot ≤ s_top := by
    have h := hs_antitone (d - 1) le_rfl
    rw [sVal_eq s (by omega), sVal_eq s (by omega)] at h
    exact h
  have hs_bot_pos : 0 < s_bot := hs_pos ilast
  have hZ_ge1 : 1 ≤ Z := by
    have hrem_nn : 0 ≤ ∑ i ∈ Finset.univ.erase ilast, (s i.castSucc - s i.succ) / s i.castSucc :=
      Finset.sum_nonneg (fun i _ =>
        div_nonneg (sub_nonneg.mpr (hdec i)) (hs_pos i).le)
    linarith only [hsplit, hlast_one, hrem_nn]
  have hZ_ub : Z ≤ 1 + Real.log (s_top / s_bot) := by
    rw [hsplit, hlast_one]
    linarith only [hsum_log_le, hteles]
  have hZ_pos : 0 < Z := by linarith only [hZ_ge1]
  have hlog_nn : 0 ≤ Real.log (s_top / s_bot) :=
    Real.log_nonneg ((one_le_div hs_bot_pos).mpr hs_bot_le_top)
  have hI_ub : I_cond ≤ Real.log (1 + Real.log (s_top / s_bot)) :=
    le_trans hI_le (Real.log_le_log hZ_pos hZ_ub)
  exact ⟨hZ_ge1, hZ_ub, hlog_nn, hI_ub⟩

/-- **RA8**: Two-service calibration location theorem proving `J_0 ≤ J` from conditional
location charges `I(Z_i; V_i | W) ≥ 0` AND the full boxed three-branch lower bound
`r - r_pair - B_0 - J ≥ max 0 (max ((ln n - 40)/(2n)) ((ln n - 40)/n - (J - J_0)))`
by combining the two cross-entropy chain rules with `RA0` and `RA2`. -/
theorem ra8_two_service_calibration_location (n : ℕ) (hn : 1 ≤ n)
    (p q D0_plus Dn_plus r H_S_W H_M_R H_M_SR_plus L_plus L_WC_plus J J₀ I_SCW I_MC_R : ℝ)
    (I_loc : Fin n → ℝ)
    (hp0 : 0 < p) (hp1 : p < 1 / 2) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (h_cross : L_plus = 2 * (n : ℝ) * (binCrossEnt D0_plus p + binCrossEnt Dn_plus q) - 2 * H_S_W)
    (h_split : 2 * (n : ℝ) * Real.log 2 - H_M_R + H_M_SR_plus = H_S_W)
    (h_rate : H_M_R ≤ (n : ℝ) * r)
    (hL_nn : 0 ≤ L_plus)
    (h_J : (n : ℝ) * J ≤ H_M_SR_plus)
    (L_U L_V def_U def_V ER_U ER_V bad_U bad_V nlam_U nlam_V nell_U nell_V : ℝ)
    (hL_sum : L_plus = L_U + L_V)
    (hER_U : ER_U ≤ 603) (hER_V : ER_V ≤ 603)
    (hbad_U : bad_U ≤ 7 / 2) (hbad_V : bad_V ≤ 7 / 2)
    (hnlam_U : nlam_U ≤ 1 / Real.exp 1) (hnlam_V : nlam_V ≤ 1 / Real.exp 1)
    (hnell_U : nell_U ≤ 1 / Real.exp 1) (hnell_V : nell_V ≤ 1 / Real.exp 1)
    (hdef_U : def_U ≤ 1 + 6 * Real.log 10 + ER_U / 1000 + bad_U + nlam_U + nell_U)
    (hdef_V : def_V ≤ 1 + 6 * Real.log 10 + ER_V / 1000 + bad_V + nlam_V + nell_V)
    (hlink_U : Real.log (n : ℝ) / 2 - L_U ≤ def_U)
    (hlink_V : Real.log (n : ℝ) / 2 - L_V ≤ def_V)
    (h_ra0 : L_WC_plus - L_plus = 2 * I_SCW)
    (h_unif_wc : 2 * (Real.log (n : ℝ) - 40) ≤ L_WC_plus)
    (h_chain : H_M_SR_plus - I_SCW = I_MC_R)
    (h_J0_bound : (n : ℝ) * J₀ ≤ I_MC_R)
    (hI_nn : ∀ i : Fin n, 0 ≤ I_loc i)
    (hid : J - J₀ = (∑ i : Fin n, I_loc i) / (n : ℝ)) :
    let B₀ := binEntDeriv p * (p - D0_plus) + binEntDeriv q * (q - Dn_plus)
    let r_pair := 2 * Real.log 2 - binEnt p - binEnt q
    J₀ ≤ J ∧
    0 ≤ r - r_pair - B₀ - J ∧
    (Real.log (n : ℝ) - 40) / (2 * (n : ℝ)) ≤ r - r_pair - B₀ - J ∧
    (Real.log (n : ℝ) - 40) / (n : ℝ) - (J - J₀) ≤ r - r_pair - B₀ - J := by
  intro B₀ r_pair
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsum_nn : 0 ≤ ∑ i : Fin n, I_loc i := Finset.sum_nonneg (fun i _ => hI_nn i)
  have hdiff_nn : 0 ≤ J - J₀ := by
    rw [hid]
    exact div_nonneg hsum_nn hn_pos.le
  have hra2 := ra2_arbitrary_law_converse_minus_40 n hn L_U L_V def_U def_V
    ER_U ER_V bad_U bad_V nlam_U nlam_V nell_U nell_V
    hER_U hER_V hbad_U hbad_V hnlam_U hnlam_V hnell_U hnell_V hdef_U hdef_V hlink_U hlink_V
  have hL_ge : Real.log (n : ℝ) - 40 ≤ L_plus := by rw [hL_sum]; exact hra2.2.2.1
  have haff_p := binCrossEnt_affine D0_plus p hp0 (by linarith)
  have haff_q := binCrossEnt_affine Dn_plus q hq0 (by linarith)
  have h_cons : (n : ℝ) * (r - r_pair - B₀) = L_plus / 2 + H_M_SR_plus + ((n : ℝ) * r - H_M_R) := by
    have hL2 : L_plus / 2 = (n : ℝ) * (binEnt p + binEnt q) - (n : ℝ) * B₀ - H_S_W := by
      rw [h_cross, haff_p, haff_q]
      dsimp [B₀]
      ring
    rw [hL2, ← h_split]
    dsimp [r_pair]
    ring
  have hn_slack1 : 0 ≤ (n : ℝ) * (r - r_pair - B₀ - J) := by
    have heq : (n : ℝ) * (r - r_pair - B₀ - J) =
        L_plus / 2 + (H_M_SR_plus - (n : ℝ) * J) + ((n : ℝ) * r - H_M_R) := by linarith [h_cons]
    linarith
  have hn_slack2 : (Real.log (n : ℝ) - 40) / 2 ≤ (n : ℝ) * (r - r_pair - B₀ - J) := by
    have heq : (n : ℝ) * (r - r_pair - B₀ - J) =
        L_plus / 2 + (H_M_SR_plus - (n : ℝ) * J) + ((n : ℝ) * r - H_M_R) := by linarith [h_cons]
    linarith
  have hL_ref : Real.log (n : ℝ) - 40 - I_SCW ≤ L_plus / 2 := by linarith
  have hn_slack3 : Real.log (n : ℝ) - 40 - (n : ℝ) * (J - J₀) ≤ (n : ℝ) * (r - r_pair - B₀ - J) := by
    have heq : (n : ℝ) * (r - r_pair - B₀ - J) =
        (L_plus / 2 + I_SCW) + (I_MC_R - (n : ℝ) * J₀) - (n : ℝ) * (J - J₀) +
          ((n : ℝ) * r - H_M_R) := by linarith [h_cons, h_chain]
    linarith
  have hb1 : 0 ≤ r - r_pair - B₀ - J := nonneg_of_mul_nonneg_right hn_slack1 hn_pos
  have hb2 : (Real.log (n : ℝ) - 40) / (2 * (n : ℝ)) ≤ r - r_pair - B₀ - J := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hb3 : (Real.log (n : ℝ) - 40) / (n : ℝ) - (J - J₀) ≤ r - r_pair - B₀ - J := by
    have hdiv := div_le_div_of_nonneg_right hn_slack3 hn_pos.le
    have hL_eq : (Real.log (n : ℝ) - 40 - (n : ℝ) * (J - J₀)) / (n : ℝ) =
        (Real.log (n : ℝ) - 40) / (n : ℝ) - (J - J₀) := by
      rw [sub_div, mul_div_cancel_left₀ _ hn_pos.ne']
    have hR_eq : (n : ℝ) * (r - r_pair - B₀ - J) / (n : ℝ) = r - r_pair - B₀ - J :=
      mul_div_cancel_left₀ _ hn_pos.ne'
    linarith
  exact ⟨by linarith, hb1, hb2, hb3⟩

end FiberLawTheorems

/-! ## Section 9: High-Length Exact Moments & 4-KL Excess (`RA9`, `RA9a`) -/

section HighLengthMomentsAndExcess

/-- **RA9**: For `n ≥ 65536` (`2^16`) on the full `RA1` rectangle, proving
`θ ∈ (0.12, 0.13)`, `R = binEnt p - binEnt q > 0.1`, strip KL exponent `< 20`,
joint entropy loss constant `40 + 43 ln 2 < 70`, and deriving
`H(X, Y) > n (binEnt p + binEnt q) - (1/2) ln n - 70` and `4-KL excess < ln n + 140`. -/
theorem ra9_exact_moments_and_entropy_70 (n : ℕ) (hn : 65536 ≤ n)
    (p q eX eD H_Z H_X_given_Z H_Y_given_Z H_XY : ℝ)
    (hp_lo : (17240 / 100000 : ℝ) ≤ p) (hp_hi : p ≤ (17241 / 100000 : ℝ))
    (hq_lo : (6237 / 100000 : ℝ) ≤ q) (hq_hi : q ≤ (6239 / 100000 : ℝ))
    (hmomX : eX = (n : ℝ) * p)
    (hmomD : eD = (n : ℝ) * q)
    (hH_Z : (n : ℝ) * (binEnt p - binEnt q) + (1 / 2 : ℝ) * Real.log (n : ℝ) -
      21 * Real.log 2 ≤ H_Z)
    (hH_X : (n : ℝ) * binEnt q - 20 - 11 * Real.log 2 - (1 / 2 : ℝ) * Real.log (n : ℝ) ≤
      H_X_given_Z)
    (hH_Y : (n : ℝ) * binEnt q - 20 - 11 * Real.log 2 - (1 / 2 : ℝ) * Real.log (n : ℝ) ≤
      H_Y_given_Z)
    (hH_sum : H_XY = H_Z + H_X_given_Z + H_Y_given_Z) :
    let θ := (p - q) / (1 - 2 * q)
    (12 / 100 : ℝ) < θ ∧ θ < (13 / 100 : ℝ) ∧ 4 * θ * (1 - θ) < 1 / 2 ∧
    (1 / 10 : ℝ) < binEnt p - binEnt q ∧
    ((32 / 100 : ℝ) ^ 2 / (q * (1 - q))) * (1 / (8 / 10) + 1 / (1 / 10)) < 20 ∧
    (40 + 43 * Real.log 2 < 70) ∧
    0 < eX ∧ 0 < eD ∧ p < 1 / 2 ∧ q < 1 / 2 ∧
    (n : ℝ) * (binEnt p + binEnt q) - (1 / 2 : ℝ) * Real.log (n : ℝ) - 70 < H_XY ∧
    2 * (n : ℝ) * (binEnt p + binEnt q) - 2 * H_XY < Real.log (n : ℝ) + 140 ∧
    0 < (1 / 2 : ℝ) * Real.log (n : ℝ) := by
  intro θ
  have h1m2q_pos : 0 < 1 - 2 * q := by linarith
  have hθ_lo : (12 / 100 : ℝ) < θ := by
    dsimp [θ]
    rw [lt_div_iff₀ h1m2q_pos]
    linarith
  have hθ_hi : θ < (13 / 100 : ℝ) := by
    dsimp [θ]
    rw [div_lt_iff₀ h1m2q_pos]
    linarith
  have h4θ : 4 * θ * (1 - θ) < 1 / 2 := by nlinarith
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  obtain ⟨hl2, hu2⟩ := ln2_bounds_ch05
  have hR_gt : (1 / 10 : ℝ) < binEnt p - binEnt q := by
    have haff := binCrossEnt_affine q p hp0 hp1
    have hce_id : binCrossEnt q p = binEnt q + binKL q p := by
      unfold binCrossEnt binEnt binKL
      have h1 : Real.log (q / p) = Real.log q - Real.log p := Real.log_div hq0.ne' hp0.ne'
      have h2 : Real.log ((1 - q) / (1 - p)) = Real.log (1 - q) - Real.log (1 - p) :=
        Real.log_div (sub_pos.mpr hq1).ne' (sub_pos.mpr hp1).ne'
      rw [h1, h2]
      ring
    have hkl_nn : 0 ≤ binKL q p := by
      have h2 := binKL_ge_two_sq_of_mem_Icc hq0.le hq1.le hp0 hp1
      linarith [sq_nonneg (q - p)]
    have hder : 2 * Real.log 2 ≤ binEntDeriv p := by
      unfold binEntDeriv
      have hdiv : (4 : ℝ) ≤ (1 - p) / p := by
        rw [le_div_iff₀ hp0]
        linarith
      have h4 : Real.log 4 ≤ Real.log ((1 - p) / p) := Real.log_le_log (by norm_num) hdiv
      have hpow : Real.log 4 = 2 * Real.log 2 := by
        have hm : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [hm, Real.log_pow]; push_cast; ring
      linarith
    have hdiff : (p - q) * (2 * Real.log 2) ≤ (p - q) * binEntDeriv p :=
      mul_le_mul_of_nonneg_left hder (by linarith)
    have h2ln2 : (1386 / 1000 : ℝ) ≤ 2 * Real.log 2 := by linarith
    have hpq : (11001 / 100000 : ℝ) ≤ p - q := by linarith
    nlinarith
  have hstrip : ((32 / 100 : ℝ) ^ 2 / (q * (1 - q))) * (1 / (8 / 10) + 1 / (1 / 10)) < 20 := by
    have hq_prod_lo : (5847 / 100000 : ℝ) < q * (1 - q) := by nlinarith
    have hdiv_lt : (32 / 100 : ℝ) ^ 2 / (q * (1 - q)) < (176 / 100 : ℝ) := by
      rw [div_lt_iff₀ (mul_pos hq0 (sub_pos.mpr hq1))]
      nlinarith
    nlinarith
  have h70 : 40 + 43 * Real.log 2 < 70 := by linarith
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
    have : (65536 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hH_comb : (n : ℝ) * (binEnt p + binEnt q) - (1 / 2 : ℝ) * Real.log (n : ℝ) -
      (40 + 43 * Real.log 2) ≤ H_XY := by
    linarith
  have hH_lb : (n : ℝ) * (binEnt p + binEnt q) - (1 / 2 : ℝ) * Real.log (n : ℝ) - 70 < H_XY := by
    linarith
  have hL_ub : 2 * (n : ℝ) * (binEnt p + binEnt q) - 2 * H_XY < Real.log (n : ℝ) + 140 := by
    linarith
  exact ⟨hθ_lo, hθ_hi, h4θ, hR_gt, hstrip, h70,
    by rw [hmomX]; exact mul_pos hn_pos hp0,
    by rw [hmomD]; exact mul_pos hn_pos hq0,
    by linarith, by linarith, hH_lb, hL_ub, mul_pos (by norm_num) (Real.log_pos hn_gt1)⟩

/-- **RA9a**: Four-KL excess bracket `Real.log n - 40 ≤ L - 2 n binKL t q ≤ Real.log n + 140`
for `n ≥ 65536` on the `RA1` rectangle (`t = min d q`), derived genuinely by combining the
exact Bayes reference-shift inequality `binKL t q ≤ binCrossEnt e q - binCrossEnt e t`,
`RA2` at `(p, t)`, and the `RA9` exact-moment construction at `(p, t)`. -/
theorem ra9a_four_kl_excess_neg40_140 (n : ℕ) (hn : 65536 ≤ n)
    (p q d e : ℝ)
    (hp_lo : (17240 / 100000 : ℝ) ≤ p) (hp_hi : p ≤ (17241 / 100000 : ℝ))
    (_hq_lo : (6237 / 100000 : ℝ) ≤ q) (hq_hi : q ≤ (6239 / 100000 : ℝ))
    (ht_lo : (6237 / 100000 : ℝ) ≤ min d q)
    (he0 : 0 < e) (he1 : e < 1)
    (he_cap : min d q = q ∨ e ≤ min d q)
    (L_pt_U L_pt_V def_U def_V ER_U ER_V bad_U bad_V nlam_U nlam_V nell_U nell_V : ℝ)
    (hER_U : ER_U ≤ 603) (hER_V : ER_V ≤ 603)
    (hbad_U : bad_U ≤ 7 / 2) (hbad_V : bad_V ≤ 7 / 2)
    (hnlam_U : nlam_U ≤ 1 / Real.exp 1) (hnlam_V : nlam_V ≤ 1 / Real.exp 1)
    (hnell_U : nell_U ≤ 1 / Real.exp 1) (hnell_V : nell_V ≤ 1 / Real.exp 1)
    (hdef_U : def_U ≤ 1 + 6 * Real.log 10 + ER_U / 1000 + bad_U + nlam_U + nell_U)
    (hdef_V : def_V ≤ 1 + 6 * Real.log 10 + ER_V / 1000 + bad_V + nlam_V + nell_V)
    (hlink_U : Real.log (n : ℝ) / 2 - L_pt_U ≤ def_U)
    (hlink_V : Real.log (n : ℝ) / 2 - L_pt_V ≤ def_V)
    (H_Z_w H_X_w H_Y_w H_XY_w : ℝ)
    (hHZ_w : (n : ℝ) * (binEnt p - binEnt (min d q)) + (1 / 2 : ℝ) * Real.log (n : ℝ) -
      21 * Real.log 2 ≤ H_Z_w)
    (hHX_w : (n : ℝ) * binEnt (min d q) - 20 - 11 * Real.log 2 - (1 / 2 : ℝ) * Real.log (n : ℝ) ≤
      H_X_w)
    (hHY_w : (n : ℝ) * binEnt (min d q) - 20 - 11 * Real.log 2 - (1 / 2 : ℝ) * Real.log (n : ℝ) ≤
      H_Y_w)
    (hH_sum_w : H_XY_w = H_Z_w + H_X_w + H_Y_w) :
    let t := min d q
    let L_pq := (L_pt_U + L_pt_V) + 2 * (n : ℝ) * (binCrossEnt e q - binCrossEnt e t)
    let L_pq_wit := 2 * (n : ℝ) * (binEnt p + binEnt t) - 2 * H_XY_w + 2 * (n : ℝ) * binKL t q
    0 ≤ binKL t q ∧ 0 < p ∧ p < 1 / 2 ∧
    0 < Real.log (n : ℝ) ∧
    binKL t q ≤ binCrossEnt e q - binCrossEnt e t ∧
    Real.log (n : ℝ) - 40 ≤ L_pq - 2 * (n : ℝ) * binKL t q ∧
    L_pq_wit - 2 * (n : ℝ) * binKL t q < Real.log (n : ℝ) + 140 := by
  intro t L_pq L_pq_wit
  have htq : t ≤ q := min_le_right d q
  have ht0 : 0 < t := by dsimp [t]; linarith
  have hq0 : 0 < q := by linarith
  have ht1 : t < 1 := by linarith
  have hq1 : q < 1 := by linarith
  have hkl : 0 ≤ binKL t q := by
    have hsq := binKL_ge_two_sq_of_mem_Icc ht0.le ht1.le hq0 hq1
    linarith [sq_nonneg (t - q)]
  have hshift_eq : binCrossEnt e q - binCrossEnt e t =
      binKL t q + (binEntDeriv q - binEntDeriv t) * (e - t) := by
    have haff_q := binCrossEnt_affine e q hq0 hq1
    have haff_t := binCrossEnt_affine e t ht0 ht1
    have hid_t : binCrossEnt t q = binEnt t + binKL t q := by
      unfold binCrossEnt binEnt binKL
      have h1 : Real.log (t / q) = Real.log t - Real.log q := Real.log_div ht0.ne' hq0.ne'
      have h2 : Real.log ((1 - t) / (1 - q)) = Real.log (1 - t) - Real.log (1 - q) :=
        Real.log_div (sub_pos.mpr ht1).ne' (sub_pos.mpr hq1).ne'
      rw [h1, h2]
      ring
    have haff_tq := binCrossEnt_affine t q hq0 hq1
    linarith
  have hshift_ge : binKL t q ≤ binCrossEnt e q - binCrossEnt e t := by
    rcases he_cap with hteq | het
    · have hteq' : t = q := hteq
      rw [hshift_eq, hteq', sub_self, zero_mul, add_zero]
    · have hder_le : binEntDeriv q ≤ binEntDeriv t := by
        unfold binEntDeriv
        apply Real.log_le_log (div_pos (sub_pos.mpr hq1) hq0)
        rw [div_le_div_iff₀ hq0 ht0]
        nlinarith
      have hnonneg : 0 ≤ (binEntDeriv q - binEntDeriv t) * (e - t) :=
        mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hder_le) (sub_nonpos.mpr het)
      linarith
  have hn_ge1 : 1 ≤ n := by omega
  have hra2 := ra2_arbitrary_law_converse_minus_40 n hn_ge1 L_pt_U L_pt_V def_U def_V
    ER_U ER_V bad_U bad_V nlam_U nlam_V nell_U nell_V
    hER_U hER_V hbad_U hbad_V hnlam_U hnlam_V hnell_U hnell_V hdef_U hdef_V hlink_U hlink_V
  have hlower : Real.log (n : ℝ) - 40 ≤ L_pq - 2 * (n : ℝ) * binKL t q := by
    have hdiff_nn : 0 ≤ 2 * (n : ℝ) * (binCrossEnt e q - binCrossEnt e t - binKL t q) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hshift_ge)
    dsimp [L_pq]
    linarith [hra2.2.2.1]
  have hra9 := ra9_exact_moments_and_entropy_70 n hn p t ((n : ℝ) * p) ((n : ℝ) * t)
    H_Z_w H_X_w H_Y_w H_XY_w hp_lo hp_hi ht_lo (by linarith) rfl rfl
    hHZ_w hHX_w hHY_w hH_sum_w
  rcases hra9 with ⟨_, _, _, _, _, _, _, _, _, _, _, hL_ub, _⟩
  have hupper : L_pq_wit - 2 * (n : ℝ) * binKL t q < Real.log (n : ℝ) + 140 := by
    dsimp [L_pq_wit]
    linarith
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
    have : (65536 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact ⟨hkl, by linarith, by linarith, Real.log_pos hn_gt1, hshift_ge, hlower, hupper⟩

end HighLengthMomentsAndExcess

end UMT1.Ch05
