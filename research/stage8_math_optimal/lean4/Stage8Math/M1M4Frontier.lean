import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Stage 8 Math Lab: Certified Track B Frontier (`Stage8Math.M1M4Frontier`)

Self-contained, zero-`sorry`, standard-axioms-only Lean 4.36.0 formalization of all 21 root
theorems (extending the 10 pre-staged kernels in `M1M4Kernels.lean` with all 11 v2.1 closure
kernels from `M1_M2_M3_M4_DRAFT.md` §5.2, numerically certified 10/10 PASS with `0`
counterexamples in `#71`):

1. **M4 Closure Kernels (`Thm M4.1`)**:
   - `m4_coset_bad_event_linear_bound`: midpoint-coset `|N|`-linear bound across both
     `u ≥ Δ` and `u < Δ`, plus the general `|s_raw - s| ≤ 2|N| + Δ/2` identity.
   - `m4_endpoint_coupling_and_strip_kernel`: endpoint coupling, antitone `u exp(-a u)`,
     and exact `K`-cancellation identity.
   - `m4_tail_gaussian_exp_bound`: tightened `t * exp(-t^2 / 4) ≤ 1`.
   - `m4_two_point_strip_barrier`: exact `Δs^2 * exp(-Δs^2 / τ^2) ≥ min(τ^2 e^{-1}, u ln(u) r^2) > 192 r^2`
     for all `u = τ / r ≥ 200` and `τ ≤ Δs ≤ τ √(ln u)`.
2. **M1 Closure Kernels (`Lemma M1.0`, `Thms M1.1–M1.3`)**:
   - `m1_fiber_cs_bound`: complete combinatorial `3 × 3` sign-split Cauchy–Schwarz fiber bound.
   - `m1_liouville_plateau_exact` & `m1_continued_fraction_floor_shift`.
   - `m1_monomial_span_slow_step`: elementary slow-growth step `∃ j, d(j+1) ≤ (1 + θ) d(j)`
     for any `1 ≤ d(j) ≤ (j+1)^M`.
   - `m1_leading_digit_radix_gap`: exact geometric-series leading-digit dominance `> sep / 2`.
   - `m1_sqrt2_pair_norm_gap`: `1 ≤ |p^2 - 2 q^2|` and `1 / ((1 + √2) m + 1) ≤ |p + q √2|`
     for all `(p, q) ∈ ℤ² \ {(0, 0)}`, `|p|, |q| ≤ m`.
   - `m1_scube_constellation_admissible`: strict admissibility & `> D_*` separation on all 6
     forms `{S₁, S₂, S₃, e₁, e₂, e₃}` for the repaired `S_K^3` constellation (`#68`/`#70`).
3. **M2 Continuum Slope-`1` Closure Kernels (`Thms M2.1–M2.3`, 100% Fourier-Free)**:
   - `m2_joint_exponent_beats_g9` & `m2_boundary_kappa_small_budget` (`σ = r/10` trap).
   - `m2_joint_collision_vertical_offset`: `|j₁ - j₂| ≤ |i₁ - i₂| + 2 ≤ |i₁ - i₂| + 3`.
   - `m2_dyadic_maximal_disjoint_sum`: disjoint `[a_k, b_k) ⊆ [0, 1]` length sum `≤ 1`,
     maximal-bin `< 1/8` mass culling, and `≤ 4 * bad` culling.
   - `m2_two_query_target_subtract`: `|t - t'| * |s - s'| ≤ |t - t'| * |Fs - Fs'| ≤ 2 E`.
4. **M3 Unconditional `7/8` Closure Kernels (`Thms M3.1–M3.2`)**:
   - `m3_veronese_exponent_corrected`, `m3_mahler_uk_threshold`, `m3_reader_complexity_corrected`.
   - `m3_vertical_replication_gap`: inter-block separation `≥ (5/2) h` for all `j ≠ j'`.
   - `m3_quarter_slope_readout_identity`: exact `c = 1/4` linear readout identity and legal
     action `a ∈ [0, 3/4] ⊆ [0, 1]`.
-/

namespace Stage8Math.M1M4Frontier

open scoped BigOperators

/-! ## Section 1: M4 — Coset Bad-Event Bound, Strip Packing Kernel, & Two-Point Barrier -/

/-- **Root Theorem 1 (`m4_coset_bad_event_linear_bound` — Thm M4.1 Part A)**:
1. Midpoint-coset linear error: `|s_raw - (s + N)| ≤ H/2 ∧ (H - Δ)/2 ≤ |N| ⇒ |s_raw - s| ≤ 2|N| + Δ/2`.
2. Full target squared-error bound across BOTH `u ≥ r/16` and `u < r/16`:
   `(T_hat - T)^2 ≤ (18/25)*r^2 + (441/2)*N^2`. -/
theorem m4_coset_bad_event_linear_bound :
    (∀ s s_raw N H Δ : ℝ,
      |s_raw - (s + N)| ≤ H / 2 → (H - Δ) / 2 ≤ |N| →
      |s_raw - s| ≤ 2 * |N| + Δ / 2) ∧
    (∀ r u H s s_hat z z_hat N Fs Fs_hat t : ℝ,
      0 < r → 0 < u → u ≤ |N| → H ≤ 2 * u + 3 * (r / 16) →
      |s_hat - (s + N)| ≤ H / 2 → |z_hat - z| ≤ r / 16 →
      |Fs_hat - Fs| ≤ 3 * |s_hat - s| → 0 ≤ t → t ≤ 1 →
      |s_hat - s| ≤ 5 / 32 * r + 7 / 2 * |N| ∧
      |(z_hat - t * Fs_hat) - (z - t * Fs)| ≤ 3 / 5 * r + 21 / 2 * |N| ∧
      ((z_hat - t * Fs_hat) - (z - t * Fs)) ^ 2 ≤ 18 / 25 * r ^ 2 + 441 / 2 * N ^ 2) := by
  refine ⟨?_, ?_⟩
  · intro s s_raw N H Δ hcos hN
    have htri : |s_raw - s| ≤ |s_raw - (s + N)| + |N| := by
      have hsplit : s_raw - s = (s_raw - (s + N)) + N := by ring
      rw [hsplit]
      exact abs_add_le _ _
    linarith
  · intro r u H s s_hat z z_hat N Fs Fs_hat t _ _ hN hH hcoset hz hF ht0 ht1
    have hs_tri : |s_hat - s| ≤ H / 2 + |N| := by
      have hsplit : s_hat - s = (s_hat - (s + N)) + N := by ring
      rw [hsplit]
      exact le_trans (abs_add_le _ _) (by linarith)
    have hs_bound : |s_hat - s| ≤ 5 / 32 * r + 7 / 2 * |N| := by
      by_cases hcase : r / 16 ≤ u
      · linarith
      · have hN_nn : 0 ≤ |N| := abs_nonneg N
        linarith
    have hT_bound : |(z_hat - t * Fs_hat) - (z - t * Fs)| ≤ 3 / 5 * r + 21 / 2 * |N| := by
      have hrew : (z_hat - t * Fs_hat) - (z - t * Fs) = (z_hat - z) - t * (Fs_hat - Fs) := by ring
      rw [hrew]
      have h1 : |(z_hat - z) - t * (Fs_hat - Fs)| ≤ |z_hat - z| + |t * (Fs_hat - Fs)| :=
        abs_sub _ _
      have h2 : |t * (Fs_hat - Fs)| = t * |Fs_hat - Fs| := by
        rw [abs_mul, abs_of_nonneg ht0]
      have h3 : t * |Fs_hat - Fs| ≤ 1 * (3 * |s_hat - s|) :=
        mul_le_mul ht1 hF (abs_nonneg _) (by norm_num)
      linarith
    have hsq : ((z_hat - t * Fs_hat) - (z - t * Fs)) ^ 2 ≤ 18 / 25 * r ^ 2 + 441 / 2 * N ^ 2 := by
      have hnn : 0 ≤ |(z_hat - t * Fs_hat) - (z - t * Fs)| := abs_nonneg _
      have hsq1 : ((z_hat - t * Fs_hat) - (z - t * Fs)) ^ 2 ≤ (3 / 5 * r + 21 / 2 * |N|) ^ 2 := by
        rw [← sq_abs ((z_hat - t * Fs_hat) - (z - t * Fs))]
        exact pow_le_pow_left₀ hnn hT_bound 2
      have hsq2 : (3 / 5 * r + 21 / 2 * |N|) ^ 2 ≤ 2 * (3 / 5 * r) ^ 2 + 2 * (21 / 2 * |N|) ^ 2 := by
        nlinarith [sq_nonneg (3 / 5 * r - 21 / 2 * |N|)]
      have hN2 : |N| ^ 2 = N ^ 2 := sq_abs N
      have hrew : 2 * (3 / 5 * r) ^ 2 + 2 * (21 / 2 * |N|) ^ 2 =
          18 / 25 * r ^ 2 + 441 / 2 * N ^ 2 := by
        have : (21 / 2 * |N|) ^ 2 = (441 / 4) * |N| ^ 2 := by ring
        rw [this, hN2]; ring
      linarith
    exact ⟨hs_bound, hT_bound, hsq⟩

/-- **Root Theorem 2 (`m4_endpoint_coupling_and_strip_kernel` — Thm M4.1 Part B)**:
Endpoint coupling quadratic bound, antitone `u ↦ u * exp(-a * u)` on `[1/a, ∞)`, and exact
`K`-cancellation identity. -/
theorem m4_endpoint_coupling_and_strip_kernel :
    (∀ e₀ e₁ : ℝ, (1 / 4 : ℝ) * (e₀ - e₁) ^ 2 + e₀ ^ 2 ≤ (3 / 2 : ℝ) * (e₀ ^ 2 + e₁ ^ 2)) ∧
    (∀ a u v : ℝ, 0 < a → 1 / a ≤ u → u ≤ v → v * Real.exp (-a * v) ≤ u * Real.exp (-a * u)) ∧
    (∀ r σ K : ℝ, 0 < r → 0 < σ → 0 < K → r * Real.sqrt K ≤ σ →
      let wK := (σ / Real.sqrt K) * Real.sqrt (2 * Real.log (σ / (r * Real.sqrt K)))
      (1 / 16 : ℝ) * wK ^ 2 * Real.exp (-(K * wK ^ 2 / σ ^ 2)) =
        (1 / 8 : ℝ) * Real.log (σ / (r * Real.sqrt K)) * r ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e₀ e₁
    nlinarith [sq_nonneg (e₀ + e₁), sq_nonneg e₁]
  · intro a u v ha hu huv
    have hu_pos : 0 < u := lt_of_lt_of_le (div_pos one_pos ha) hu
    have h1 : 1 ≤ a * u := by linarith [(div_le_iff₀ ha).mp hu]
    have h2 : v / u ≤ 1 + a * (v - u) := by
      rw [div_le_iff₀ hu_pos]
      nlinarith
    have hexp := Real.add_one_le_exp (a * (v - u))
    have h3 : v / u ≤ Real.exp (a * (v - u)) := by linarith
    have h4 : v ≤ u * Real.exp (a * (v - u)) := by linarith [(div_le_iff₀ hu_pos).mp h3]
    have hmul := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-a * v)).le
    have hcomb : Real.exp (a * (v - u)) * Real.exp (-a * v) = Real.exp (-a * u) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith [show u * Real.exp (a * (v - u)) * Real.exp (-a * v) = u * Real.exp (-a * u) by
      rw [mul_assoc, hcomb]]
  · intro r σ K hr hσ hK hratio wK
    have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
    have hratio_ge1 : 1 ≤ σ / (r * Real.sqrt K) := (one_le_div (by positivity)).mpr hratio
    have hlog_nn : 0 ≤ Real.log (σ / (r * Real.sqrt K)) := Real.log_nonneg hratio_ge1
    have hwK_sq : wK ^ 2 = (σ ^ 2 / K) * (2 * Real.log (σ / (r * Real.sqrt K))) := by
      dsimp [wK]
      rw [mul_pow, div_pow, Real.sq_sqrt hK.le, Real.sq_sqrt (by linarith)]
    have harg : -(K * wK ^ 2 / σ ^ 2) = Real.log ((r * Real.sqrt K / σ) ^ 2) := by
      rw [hwK_sq]
      have hsimpl : -(K * ((σ ^ 2 / K) * (2 * Real.log (σ / (r * Real.sqrt K)))) / σ ^ 2) =
          -(2 * Real.log (σ / (r * Real.sqrt K))) := by
        field_simp [hK.ne', hσ.ne']
      rw [hsimpl, Real.log_pow, Real.log_div (by positivity) hσ.ne',
        Real.log_div hσ.ne' (by positivity)]
      push_cast; ring
    rw [harg, Real.exp_log (by positivity), hwK_sq, div_pow, mul_pow, Real.sq_sqrt hK.le]
    field_simp [hK.ne', hσ.ne']
    ring

/-- **Root Theorem 3 (`m4_tail_gaussian_exp_bound` — Thm M4.1 Part A tightened)**:
For every `t : ℝ`, `t * exp(-t^2 / 4) ≤ 1`. -/
theorem m4_tail_gaussian_exp_bound (t : ℝ) :
    t * Real.exp (-(t ^ 2 / 4)) ≤ 1 := by
  have h1 : t ≤ 1 + t ^ 2 / 4 := by nlinarith [sq_nonneg (t - 2)]
  have hexp := Real.add_one_le_exp (t ^ 2 / 4)
  have h2 : t ≤ Real.exp (t ^ 2 / 4) := by linarith
  have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(t ^ 2 / 4))).le
  have hcancel : Real.exp (t ^ 2 / 4) * Real.exp (-(t ^ 2 / 4)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith

private lemma exp_one_lt_four : Real.exp 1 < 4 := by
  have hneg := Real.add_one_le_exp (-(1 / 4 : ℝ))
  have hpos : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by linarith
  have hinv : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    have hmul := mul_le_mul_of_nonneg_left hpos (Real.exp_pos (1 / 4 : ℝ)).le
    have hcancel : Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  have hpow : Real.exp (1 / 4 : ℝ) ^ 4 ≤ (4 / 3 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hinv 4
  have h4 : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    congr 1; norm_num
  rw [h4] at hpow
  norm_num at hpow
  linarith

/-- **Root Theorem 4 (`m4_two_point_strip_barrier` — Thm M4.1 v2.1)**:
For `r > 0`, `τ > 0`, `u = τ / r ≥ 200`, and `τ ≤ Δs ≤ τ √(ln u)`:
`192 * r^2 < min (τ^2 * exp(-1)) (u * ln(u) * r^2) ≤ Δs^2 * exp(-(Δs^2 / τ^2))`. -/
theorem m4_two_point_strip_barrier {r τ Δs : ℝ}
    (hr : 0 < r) (hτ : 0 < τ) (hu : 200 ≤ τ / r)
    (hlo : τ ≤ Δs) (hhi : Δs ≤ τ * Real.sqrt (Real.log (τ / r))) :
    let u := τ / r
    192 * r ^ 2 < min (τ ^ 2 * Real.exp (-1)) (u * Real.log u * r ^ 2) ∧
    min (τ ^ 2 * Real.exp (-1)) (u * Real.log u * r ^ 2) ≤
      Δs ^ 2 * Real.exp (-(Δs ^ 2 / τ ^ 2)) := by
  intro u
  have hu_pos : 0 < u := by linarith
  have he1_lt : Real.exp 1 < 4 := exp_one_lt_four
  have hlog_gt1 : 1 < Real.log u := by
    have hlt : Real.exp 1 < u := by linarith
    have hl := Real.log_lt_log (Real.exp_pos 1) hlt
    rwa [Real.log_exp] at hl
  have hτ_eq : τ = u * r := by
    dsimp [u]
    field_simp [hr.ne']
  have h192_left : 192 * r ^ 2 < τ ^ 2 * Real.exp (-1) := by
    have hexp_gt : (1 / 4 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg]
      have hmul := mul_lt_mul_of_pos_right he1_lt (inv_pos.mpr (Real.exp_pos 1))
      rw [mul_inv_cancel₀ (Real.exp_pos 1).ne'] at hmul
      linarith
    have hτ2 : 40000 * r ^ 2 ≤ τ ^ 2 := by
      rw [hτ_eq, mul_pow]
      have h200 : (40000 : ℝ) ≤ u ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right h200 (sq_nonneg r)
    have h1 : (40000 * r ^ 2) * (1 / 4 : ℝ) < τ ^ 2 * Real.exp (-1) :=
      mul_lt_mul' hτ2 hexp_gt (by norm_num) (by positivity)
    have h2 : 192 * r ^ 2 < (40000 * r ^ 2) * (1 / 4 : ℝ) := by nlinarith
    linarith
  have h192_right : 192 * r ^ 2 < u * Real.log u * r ^ 2 := by
    have h1 : (192 : ℝ) < u * Real.log u := by nlinarith
    exact mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hr)
  refine ⟨lt_min h192_left h192_right, ?_⟩
  -- Antitone x ↦ x * exp(-x) on [1, ln u] with x = Δs^2 / τ^2
  set x := Δs ^ 2 / τ ^ 2
  have hx_ge1 : 1 ≤ x := by
    dsimp [x]
    rw [one_le_div (sq_pos_of_pos hτ)]
    nlinarith
  have hx_le : x ≤ Real.log u := by
    dsimp [x]
    rw [div_le_iff₀ (sq_pos_of_pos hτ)]
    have hsq : Δs ^ 2 ≤ (τ * Real.sqrt (Real.log u)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hhi 2
    rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq
    linarith
  have hanti := m4_endpoint_coupling_and_strip_kernel.2.1 1 x (Real.log u) one_pos
    (by rwa [div_one]) hx_le
  simp only [neg_mul, one_mul] at hanti
  rw [Real.exp_neg, Real.exp_log hu_pos] at hanti
  have hmul := mul_le_mul_of_nonneg_left hanti (sq_nonneg τ)
  have hlhs_eq : τ ^ 2 * (Real.log u * u⁻¹) = u * Real.log u * r ^ 2 := by
    rw [hτ_eq]
    field_simp [hu_pos.ne']
  have hrhs_eq : τ ^ 2 * (x * Real.exp (-x)) = Δs ^ 2 * Real.exp (-(Δs ^ 2 / τ ^ 2)) := by
    dsimp [x]
    field_simp [hτ.ne']
  rw [hlhs_eq, hrhs_eq] at hmul
  exact le_trans (min_le_right _ _) hmul

/-! ## Section 2: M1 — Fiber CS Bound, Slow-Step, Radix Dominance, `ℤ[√2]` Norm & `S_K^3` -/

private lemma min_mul_le_sqrt {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C) :
    min (a * b) C ≤ Real.sqrt (C * a * b) := by
  have hnn : 0 ≤ min (a * b) C := le_min (mul_nonneg ha hb) hC
  have hsq : (min (a * b) C) ^ 2 ≤ C * a * b := by
    have h1 : min (a * b) C ≤ a * b := min_le_left _ _
    have h2 : min (a * b) C ≤ C := min_le_right _ _
    have hm := mul_le_mul h2 h1 hnn hC
    linarith [show min (a * b) C * min (a * b) C = (min (a * b) C) ^ 2 by ring,
      show C * (a * b) = C * a * b by ring]
  calc min (a * b) C = Real.sqrt ((min (a * b) C) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt (C * a * b) := Real.sqrt_le_sqrt hsq

/-- **Root Theorem 5 (`m1_fiber_cs_bound` — Thm M1.3(1) exact `3 × 3` lower bound)**:
Any zero-error decodable subset `E ⊆ Fin N × Fin N × Fin N` for `θ ≠ 1` satisfies
`(|E| : ℝ) ≤ (2 * N - 1) * √((⌈(1 + |θ|) N⌉₊ + 1) * ⌈1 / |θ - 1|⌉₊)`. -/
theorem m1_fiber_cs_bound {N : ℕ} (hN : 1 ≤ N) {θ : ℝ} (hθ : θ ≠ 1)
    (E : Finset (Fin N × Fin N × Fin N))
    (f1 f2 : ℕ → ℕ) (f3 : ℤ → ℕ)
    (hf1 : ∀ e ∈ E, f1 (e.2.1.val + e.2.2.val) = e.1.val)
    (hf2 : ∀ e ∈ E, f2 (e.1.val + e.2.2.val) = e.2.1.val)
    (hf3 : ∀ e ∈ E, f3 ⌊(e.1.val : ℝ) + θ * (e.2.1.val : ℝ)⌋ = e.2.2.val) :
    let Zbound : ℕ := Nat.ceil ((1 + |θ|) * (N : ℝ)) + 1
    let Ubound : ℕ := Nat.ceil (1 / |θ - 1|)
    (E.card : ℝ) ≤ (2 * (N : ℝ) - 1) * Real.sqrt ((Zbound * Ubound : ℕ) : ℝ) := by
  classical
  intro Zbound Ubound
  have hθ_pos : 0 < |θ - 1| := abs_pos.mpr (sub_ne_zero.mpr hθ)
  let Mset : Finset ℕ := Finset.range (3 * N)
  let Em : ℕ → Finset (Fin N × Fin N × Fin N) :=
    fun m => E.filter (fun e => e.1.val + e.2.1.val + e.2.2.val = m)
  let Xm : ℕ → Finset ℕ :=
    fun m => (Finset.range (2 * N - 1)).filter (fun x => x + f2 x = m)
  let Ym : ℕ → Finset ℕ :=
    fun m => (Finset.range (2 * N - 1)).filter (fun y => y + f1 y = m)
  have hE_part : E.card = ∑ m ∈ Mset, (Em m).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext e
      simp only [Mset, Em, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro he
        refine ⟨e.1.val + e.2.1.val + e.2.2.val, ?_, he, rfl⟩
        have h1 := e.1.isLt; have h2 := e.2.1.isLt; have h3 := e.2.2.isLt; omega
      · rintro ⟨_, _, he, _⟩; exact he
    · intro m1 _ m2 _ hne
      exact Finset.disjoint_left.mpr fun e h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hX_sum : ∑ m ∈ Mset, (Xm m).card ≤ 2 * N - 1 := by
    rw [← Finset.card_biUnion]
    · calc (Mset.biUnion Xm).card ≤ (Finset.range (2 * N - 1)).card := by
            refine Finset.card_le_card fun x hx => ?_
            obtain ⟨_, _, hx'⟩ := Finset.mem_biUnion.mp hx
            exact (Finset.mem_filter.mp hx').1
        _ = 2 * N - 1 := Finset.card_range _
    · intro m1 _ m2 _ hne
      exact Finset.disjoint_left.mpr fun x h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hY_sum : ∑ m ∈ Mset, (Ym m).card ≤ 2 * N - 1 := by
    rw [← Finset.card_biUnion]
    · calc (Mset.biUnion Ym).card ≤ (Finset.range (2 * N - 1)).card := by
            refine Finset.card_le_card fun y hy => ?_
            obtain ⟨_, _, hy'⟩ := Finset.mem_biUnion.mp hy
            exact (Finset.mem_filter.mp hy').1
        _ = 2 * N - 1 := Finset.card_range _
    · intro m1 _ m2 _ hne
      exact Finset.disjoint_left.mpr fun y h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hEm_xy : ∀ m ∈ Mset, (Em m).card ≤ (Xm m).card * (Ym m).card := by
    intro m _
    let φ : (Fin N × Fin N × Fin N) → ℕ × ℕ := fun e => (e.1.val + e.2.2.val, e.2.1.val + e.2.2.val)
    have hmap : ∀ e ∈ Em m, φ e ∈ Xm m ×ˢ Ym m := by
      intro e he
      have heE := (Finset.mem_filter.mp he).1
      have hem := (Finset.mem_filter.mp he).2
      have h1 := e.1.isLt; have h2 := e.2.1.isLt; have h3 := e.2.2.isLt
      rw [Finset.mem_product]; dsimp [φ]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
      · rw [hf2 e heE]; omega
      · rw [hf1 e heE]; omega
    have hinj : Set.InjOn φ (Em m : Set (Fin N × Fin N × Fin N)) := by
      intro e1 he1 e2 he2 hEq
      have he1E := (Finset.mem_filter.mp he1).1
      have he2E := (Finset.mem_filter.mp he2).1
      have h1_eq : e1.1.val + e1.2.2.val = e2.1.val + e2.2.2.val := congrArg Prod.fst hEq
      have h2_eq : e1.2.1.val + e1.2.2.val = e2.2.1.val + e2.2.2.val := congrArg Prod.snd hEq
      have hw1 : e1.1.val = e2.1.val := by rw [← hf1 e1 he1E, ← hf1 e2 he2E, h2_eq]
      have hw2 : e1.2.1.val = e2.2.1.val := by rw [← hf2 e1 he1E, ← hf2 e2 he2E, h1_eq]
      have hw3 : e1.2.2.val = e2.2.2.val := by omega
      exact Prod.ext (Fin.ext hw1) (Prod.ext (Fin.ext hw2) (Fin.ext hw3))
    calc (Em m).card = ((Em m).image φ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Xm m ×ˢ Ym m).card := Finset.card_le_card (Finset.image_subset_iff.mpr hmap)
      _ = (Xm m).card * (Ym m).card := Finset.card_product _ _
  have hEm_fiber : ∀ m ∈ Mset, (Em m).card ≤ Zbound * Ubound := by
    intro m _
    let zOf : (Fin N × Fin N × Fin N) → ℤ := fun e => ⌊(e.1.val : ℝ) + θ * (e.2.1.val : ℝ)⌋
    let zLo : ℤ := if 0 ≤ θ then 0 else -((Nat.ceil (|θ| * (N : ℝ)) : ℕ) : ℤ)
    let Zset : Finset ℤ := Finset.Ico zLo (zLo + (Zbound : ℤ))
    have hz_mem : ∀ e ∈ Em m, zOf e ∈ Zset := by
      intro e _
      have h1 : (e.1.val : ℝ) < (N : ℝ) := by exact_mod_cast e.1.isLt
      have h2 : (e.2.1.val : ℝ) < (N : ℝ) := by exact_mod_cast e.2.1.isLt
      have h1nn : (0 : ℝ) ≤ (e.1.val : ℝ) := Nat.cast_nonneg _
      have h2nn : (0 : ℝ) ≤ (e.2.1.val : ℝ) := Nat.cast_nonneg _
      have hZ_ge : (1 + |θ|) * (N : ℝ) ≤ (Nat.ceil ((1 + |θ|) * (N : ℝ)) : ℝ) := Nat.le_ceil _
      rw [Finset.mem_Ico]; dsimp [zOf, zLo, Zbound]
      split_ifs with hθ0
      · have habs : |θ| = θ := abs_of_nonneg hθ0
        constructor
        · exact Int.floor_nonneg.mpr (by nlinarith)
        · rw [zero_add]
          have hlt : (e.1.val : ℝ) + θ * (e.2.1.val : ℝ) <
              ((Nat.ceil ((1 + |θ|) * (N : ℝ)) + 1 : ℕ) : ℝ) := by
            push_cast; rw [habs] at hZ_ge ⊢; nlinarith
          exact Int.floor_lt.mpr (by exact_mod_cast hlt)
      · have hθneg : θ < 0 := lt_of_not_ge hθ0
        have habs : |θ| = -θ := abs_of_neg hθneg
        have hce : |θ| * (N : ℝ) ≤ (Nat.ceil (|θ| * (N : ℝ)) : ℝ) := Nat.le_ceil _
        have hce_lt : (Nat.ceil (|θ| * (N : ℝ)) : ℝ) < |θ| * (N : ℝ) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        constructor
        · have hge : -((Nat.ceil (|θ| * (N : ℝ)) : ℕ) : ℝ) ≤
              (e.1.val : ℝ) + θ * (e.2.1.val : ℝ) := by
            rw [habs] at hce ⊢; nlinarith
          exact Int.le_floor.mpr (by exact_mod_cast hge)
        · have hlt : (e.1.val : ℝ) + θ * (e.2.1.val : ℝ) <
              -((Nat.ceil (|θ| * (N : ℝ)) : ℕ) : ℝ) +
                ((Nat.ceil ((1 + |θ|) * (N : ℝ)) + 1 : ℕ) : ℝ) := by
            push_cast; nlinarith [mul_nonneg (abs_nonneg θ) h2nn]
          exact Int.floor_lt.mpr (by exact_mod_cast hlt)
    have hfiber_le : ∀ z ∈ Zset, ((Em m).filter (fun e => zOf e = z)).card ≤ Ubound := by
      intro z _
      let Fz := (Em m).filter (fun e => zOf e = z)
      by_cases hne : Fz.Nonempty
      · let W2 := Fz.image (fun e => e.2.1.val)
        have hW2_ne : W2.Nonempty := hne.image _
        let uMin := W2.min' hW2_ne
        obtain ⟨eMin, heMin_mem, heMin_u⟩ := Finset.mem_image.mp (Finset.min'_mem W2 hW2_ne)
        have heMin_Em := (Finset.mem_filter.mp heMin_mem).1
        have heMin_z := (Finset.mem_filter.mp heMin_mem).2
        have heMin_E := (Finset.mem_filter.mp heMin_Em).1
        have heMin_m := (Finset.mem_filter.mp heMin_Em).2
        let ψ : (Fin N × Fin N × Fin N) → ℕ := fun e => e.2.1.val - uMin
        have hψ_inj : Set.InjOn ψ (Fz : Set (Fin N × Fin N × Fin N)) := by
          intro e1 he1 e2 he2 hEq
          have he1_Em := (Finset.mem_filter.mp he1).1
          have he2_Em := (Finset.mem_filter.mp he2).1
          have he1_z := (Finset.mem_filter.mp he1).2
          have he2_z := (Finset.mem_filter.mp he2).2
          have he1_E := (Finset.mem_filter.mp he1_Em).1
          have he2_E := (Finset.mem_filter.mp he2_Em).1
          have he1_m := (Finset.mem_filter.mp he1_Em).2
          have he2_m := (Finset.mem_filter.mp he2_Em).2
          have hge1 : uMin ≤ e1.2.1.val := Finset.min'_le W2 _ (Finset.mem_image_of_mem _ he1)
          have hge2 : uMin ≤ e2.2.1.val := Finset.min'_le W2 _ (Finset.mem_image_of_mem _ he2)
          have hw2 : e1.2.1.val = e2.2.1.val := by dsimp [ψ] at hEq; omega
          have hw3 : e1.2.2.val = e2.2.2.val := by
            rw [← hf3 e1 he1_E, ← hf3 e2 he2_E]
            change f3 (zOf e1) = f3 (zOf e2)
            rw [he1_z, he2_z]
          have hw1 : e1.1.val = e2.1.val := by omega
          exact Prod.ext (Fin.ext hw1) (Prod.ext (Fin.ext hw2) (Fin.ext hw3))
        have hψ_range : ∀ e ∈ Fz, ψ e ∈ Finset.range Ubound := by
          intro e he
          have he_Em := (Finset.mem_filter.mp he).1
          have he_z := (Finset.mem_filter.mp he).2
          have he_E := (Finset.mem_filter.mp he_Em).1
          have he_m := (Finset.mem_filter.mp he_Em).2
          have hge : uMin ≤ e.2.1.val := Finset.min'_le W2 _ (Finset.mem_image_of_mem _ he)
          have hw3 : e.2.2.val = eMin.2.2.val := by
            rw [← hf3 e he_E, ← hf3 eMin heMin_E]
            change f3 (zOf e) = f3 (zOf eMin)
            rw [he_z, heMin_z]
          have hdiff_eq : ((e.1.val : ℝ) + θ * (e.2.1.val : ℝ)) -
              ((eMin.1.val : ℝ) + θ * (eMin.2.1.val : ℝ)) =
              (θ - 1) * ((e.2.1.val - uMin : ℕ) : ℝ) := by
            have hcast_u : ((e.2.1.val - uMin : ℕ) : ℝ) = (e.2.1.val : ℝ) - (eMin.2.1.val : ℝ) := by
              rw [Nat.cast_sub hge, heMin_u]
            have hcast_m : (e.1.val : ℝ) + (e.2.1.val : ℝ) =
                (eMin.1.val : ℝ) + (eMin.2.1.val : ℝ) := by
              have hnat : e.1.val + e.2.1.val = eMin.1.val + eMin.2.1.val := by omega
              exact_mod_cast hnat
            rw [hcast_u]; linarith
          have hfl1 := Int.floor_le ((e.1.val : ℝ) + θ * (e.2.1.val : ℝ))
          have hfl2 := Int.lt_floor_add_one ((e.1.val : ℝ) + θ * (e.2.1.val : ℝ))
          have hfl3 := Int.floor_le ((eMin.1.val : ℝ) + θ * (eMin.2.1.val : ℝ))
          have hfl4 := Int.lt_floor_add_one ((eMin.1.val : ℝ) + θ * (eMin.2.1.val : ℝ))
          have hz_eq : (zOf e : ℝ) = (zOf eMin : ℝ) := by exact_mod_cast (he_z.trans heMin_z.symm)
          have habs_lt1 : |(θ - 1) * ((e.2.1.val - uMin : ℕ) : ℝ)| < 1 := by
            rw [← hdiff_eq]
            exact abs_lt.mpr ⟨by linarith, by linarith⟩
          rw [abs_mul, abs_of_nonneg (a := ((e.2.1.val - uMin : ℕ) : ℝ)) (Nat.cast_nonneg _)] at habs_lt1
          have hlt_real : ((e.2.1.val - uMin : ℕ) : ℝ) < 1 / |θ - 1| := by
            rw [lt_div_iff₀ hθ_pos, mul_comm]; exact habs_lt1
          have hlt_ceil : ((e.2.1.val - uMin : ℕ) : ℝ) < (Ubound : ℝ) :=
            lt_of_lt_of_le hlt_real (Nat.le_ceil _)
          exact Finset.mem_range.mpr (by exact_mod_cast hlt_ceil)
        calc Fz.card = (Fz.image ψ).card := (Finset.card_image_of_injOn hψ_inj).symm
          _ ≤ (Finset.range Ubound).card := Finset.card_le_card (Finset.image_subset_iff.mpr hψ_range)
          _ = Ubound := Finset.card_range Ubound
      · change Fz.card ≤ Ubound
        rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    have hpart_z : (Em m).card = ∑ z ∈ Zset, ((Em m).filter (fun e => zOf e = z)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext e
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun he => ⟨zOf e, hz_mem e he, he, rfl⟩, fun ⟨_, _, he, _⟩ => he⟩
      · intro z1 _ z2 _ hne
        exact Finset.disjoint_left.mpr fun e h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart_z]
    calc ∑ z ∈ Zset, ((Em m).filter (fun e => zOf e = z)).card
        ≤ ∑ _z ∈ Zset, Ubound := Finset.sum_le_sum hfiber_le
      _ = Zset.card * Ubound := by rw [Finset.sum_const, smul_eq_mul]
      _ = Zbound * Ubound := by
            congr 1; dsimp [Zset]; rw [Int.card_Ico]; omega
  set C : ℝ := ((Zbound * Ubound : ℕ) : ℝ)
  have hC_nn : 0 ≤ C := Nat.cast_nonneg _
  have hE_cast : (E.card : ℝ) = ∑ m ∈ Mset, ((Em m).card : ℝ) := by exact_mod_cast hE_part
  have hterm : ∀ m ∈ Mset,
      ((Em m).card : ℝ) ≤ Real.sqrt C * (Real.sqrt ((Xm m).card : ℝ) * Real.sqrt ((Ym m).card : ℝ)) := by
    intro m hm
    have h1 : ((Em m).card : ℝ) ≤ ((Xm m).card : ℝ) * ((Ym m).card : ℝ) := by
      exact_mod_cast hEm_xy m hm
    have h2 : ((Em m).card : ℝ) ≤ C := by dsimp [C]; exact_mod_cast hEm_fiber m hm
    have hmin : ((Em m).card : ℝ) ≤ min (((Xm m).card : ℝ) * ((Ym m).card : ℝ)) C := le_min h1 h2
    have hsq := min_mul_le_sqrt (Nat.cast_nonneg (Xm m).card) (Nat.cast_nonneg (Ym m).card) hC_nn
    have hrew : Real.sqrt (C * ((Xm m).card : ℝ) * ((Ym m).card : ℝ)) =
        Real.sqrt C * (Real.sqrt ((Xm m).card : ℝ) * Real.sqrt ((Ym m).card : ℝ)) := by
      rw [mul_assoc, Real.sqrt_mul hC_nn, Real.sqrt_mul (Nat.cast_nonneg _)]
    linarith
  have hsum_le : (E.card : ℝ) ≤
      Real.sqrt C * ∑ m ∈ Mset, Real.sqrt ((Xm m).card : ℝ) * Real.sqrt ((Ym m).card : ℝ) := by
    rw [hE_cast, Finset.mul_sum]; exact Finset.sum_le_sum hterm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Mset
    (fun m => Real.sqrt ((Xm m).card : ℝ)) (fun m => Real.sqrt ((Ym m).card : ℝ))
  have hsqX : ∑ m ∈ Mset, Real.sqrt ((Xm m).card : ℝ) ^ 2 = ∑ m ∈ Mset, ((Xm m).card : ℝ) :=
    Finset.sum_congr rfl fun m _ => Real.sq_sqrt (Nat.cast_nonneg _)
  have hsqY : ∑ m ∈ Mset, Real.sqrt ((Ym m).card : ℝ) ^ 2 = ∑ m ∈ Mset, ((Ym m).card : ℝ) :=
    Finset.sum_congr rfl fun m _ => Real.sq_sqrt (Nat.cast_nonneg _)
  have h2N1 : (0 : ℝ) ≤ 2 * (N : ℝ) - 1 := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hX_le : ∑ m ∈ Mset, ((Xm m).card : ℝ) ≤ 2 * (N : ℝ) - 1 := by
    have hnat : ((∑ m ∈ Mset, (Xm m).card : ℕ) : ℝ) ≤ ((2 * N - 1 : ℕ) : ℝ) := by
      exact_mod_cast hX_sum
    have hcast : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * N)]; push_cast; ring
    simpa [hcast] using hnat
  have hY_le : ∑ m ∈ Mset, ((Ym m).card : ℝ) ≤ 2 * (N : ℝ) - 1 := by
    have hnat : ((∑ m ∈ Mset, (Ym m).card : ℕ) : ℝ) ≤ ((2 * N - 1 : ℕ) : ℝ) := by
      exact_mod_cast hY_sum
    have hcast : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * N)]; push_cast; ring
    simpa [hcast] using hnat
  have hcs_num :
      (∑ m ∈ Mset, Real.sqrt ((Xm m).card : ℝ) * Real.sqrt ((Ym m).card : ℝ)) ^ 2 ≤
        (2 * (N : ℝ) - 1) ^ 2 := by
    rw [hsqX, hsqY] at hcs
    have hY_nn : 0 ≤ ∑ m ∈ Mset, ((Ym m).card : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hprod := mul_le_mul hX_le hY_le hY_nn h2N1
    linarith [show (2 * (N : ℝ) - 1) * (2 * (N : ℝ) - 1) = (2 * (N : ℝ) - 1) ^ 2 by ring]
  have hsum_xy_le :
      ∑ m ∈ Mset, Real.sqrt ((Xm m).card : ℝ) * Real.sqrt ((Ym m).card : ℝ) ≤ 2 * (N : ℝ) - 1 := by
    have hnn : 0 ≤ ∑ m ∈ Mset, Real.sqrt ((Xm m).card : ℝ) * Real.sqrt ((Ym m).card : ℝ) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc ∑ m ∈ Mset, Real.sqrt ((Xm m).card : ℝ) * Real.sqrt ((Ym m).card : ℝ)
        = Real.sqrt ((∑ m ∈ Mset, Real.sqrt ((Xm m).card : ℝ) * Real.sqrt ((Ym m).card : ℝ)) ^ 2) :=
            (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt ((2 * (N : ℝ) - 1) ^ 2) := Real.sqrt_le_sqrt hcs_num
      _ = 2 * (N : ℝ) - 1 := Real.sqrt_sq h2N1
  calc (E.card : ℝ)
      ≤ Real.sqrt C * ∑ m ∈ Mset, Real.sqrt ((Xm m).card : ℝ) * Real.sqrt ((Ym m).card : ℝ) := hsum_le
    _ ≤ Real.sqrt C * (2 * (N : ℝ) - 1) := mul_le_mul_of_nonneg_left hsum_xy_le (Real.sqrt_nonneg _)
    _ = (2 * (N : ℝ) - 1) * Real.sqrt C := mul_comm _ _

/-- **Root Theorem 6 (`m1_liouville_plateau_exact` — Thm M1.3(2))**:
Whenever `1 ≤ θ` and `θ - 1 < 1 / 2^k1`, for every `w1, w2 : ℕ` with `w2 < 2^k1`,
`⌊w1 + θ * w2⌋ = w1 + w2`. -/
theorem m1_liouville_plateau_exact {k1 w1 w2 : ℕ} {θ : ℝ}
    (hθ1 : 1 ≤ θ) (hθu : θ - 1 < 1 / (2 : ℝ) ^ k1) (hw2 : w2 < 2 ^ k1) :
    ⌊(w1 : ℝ) + θ * (w2 : ℝ)⌋ = ((w1 + w2 : ℕ) : ℤ) := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k1 := by positivity
  have hw2_lt : (w2 : ℝ) < (2 : ℝ) ^ k1 := by exact_mod_cast hw2
  have hw2_nn : (0 : ℝ) ≤ (w2 : ℝ) := Nat.cast_nonneg w2
  have hlow : (((w1 + w2 : ℕ) : ℤ) : ℝ) ≤ (w1 : ℝ) + θ * (w2 : ℝ) := by push_cast; nlinarith
  have hhi : (w1 : ℝ) + θ * (w2 : ℝ) < (((w1 + w2 : ℕ) : ℤ) : ℝ) + 1 := by
    push_cast
    have hprod : (θ - 1) * (w2 : ℝ) < 1 := by
      have h1 : (θ - 1) * (w2 : ℝ) < (1 / (2 : ℝ) ^ k1) * (2 : ℝ) ^ k1 := by
        by_cases h0 : w2 = 0
        · subst h0; simp
        · have hw2_pos : (0 : ℝ) < (w2 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
          have hm1 : (θ - 1) * (w2 : ℝ) < (1 / (2 : ℝ) ^ k1) * (w2 : ℝ) :=
            mul_lt_mul_of_pos_right hθu hw2_pos
          have hm2 : (1 / (2 : ℝ) ^ k1) * (w2 : ℝ) < (1 / (2 : ℝ) ^ k1) * (2 : ℝ) ^ k1 :=
            mul_lt_mul_of_pos_left hw2_lt (by positivity)
          linarith
      rw [one_div_mul_cancel h2k_pos.ne'] at h1
      exact h1
    linarith
  exact Int.floor_eq_iff.mpr ⟨hlow, hhi⟩

/-- **Root Theorem 7 (`m1_continued_fraction_floor_shift` — Thm M1.3(3))**:
If `|x - y| < 1`, then `⌊x⌋ - ⌊y⌋ ∈ ({-1, 0, 1} : Finset ℤ)`. -/
theorem m1_continued_fraction_floor_shift {x y : ℝ} (hxy : |x - y| < 1) :
    ⌊x⌋ - ⌊y⌋ ∈ ({-1, 0, 1} : Finset ℤ) := by
  have habs := abs_lt.mp hxy
  have hx1 := Int.floor_le x
  have hx2 := Int.lt_floor_add_one x
  have hy1 := Int.floor_le y
  have hy2 := Int.lt_floor_add_one y
  have hlt1 : (⌊x⌋ : ℝ) - (⌊y⌋ : ℝ) < 2 := by linarith
  have hlt2 : -(2 : ℝ) < (⌊x⌋ : ℝ) - (⌊y⌋ : ℝ) := by linarith
  have hz1 : ⌊x⌋ - ⌊y⌋ < 2 := by exact_mod_cast hlt1
  have hz2 : -2 < ⌊x⌋ - ⌊y⌋ := by exact_mod_cast hlt2
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

private lemma nat_sq_le_two_pow_succ (q : ℕ) : q ^ 2 ≤ 2 ^ (q + 1) := by
  induction q with
  | zero => norm_num
  | succ n ih =>
    rcases n with _ | _ | _ | k
    · norm_num
    · norm_num
    · norm_num
    · have hih : (k + 3) ^ 2 ≤ 2 ^ (k + 4) := ih
      have h1 : (k + 4) ^ 2 ≤ 2 * (k + 3) ^ 2 := by
        have hid : 2 * (k + 3) ^ 2 = (k + 4) ^ 2 + (k ^ 2 + 4 * k + 2) := by ring
        omega
      have h2 : 2 ^ (k + 5) = 2 * 2 ^ (k + 4) := by ring
      change (k + 4) ^ 2 ≤ 2 ^ (k + 5)
      omega

private lemma bernoulli_pow_ge (θ : ℝ) (hθ : 0 ≤ θ) (n : ℕ) :
    1 + (n : ℝ) * θ ≤ (1 + θ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have h1 : (1 + (k : ℝ) * θ) * (1 + θ) ≤ (1 + θ) ^ k * (1 + θ) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg θ)]

/-- **Root Theorem 8 (`m1_monomial_span_slow_step` — Lemma M1.0 v2.1)**:
Any sequence `d : ℕ → ℕ` with `1 ≤ d j` and `d j ≤ (j + 1)^M` satisfies:
for every `θ > 0`, there exists `j : ℕ` with `(d (j + 1) : ℝ) ≤ (1 + θ) * (d j : ℝ)`. -/
theorem m1_monomial_span_slow_step (M : ℕ) (d : ℕ → ℕ)
    (h1 : ∀ j : ℕ, 1 ≤ d j) (hpoly : ∀ j : ℕ, d j ≤ (j + 1) ^ M)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ j : ℕ, (d (j + 1) : ℝ) ≤ (1 + θ) * (d j : ℝ) := by
  by_contra hno
  push Not at hno
  have hgrow : ∀ J : ℕ, (1 + θ) ^ J ≤ (d J : ℝ) := by
    intro J
    induction J with
    | zero =>
      simpa using (show (1 : ℝ) ≤ (d 0 : ℝ) by exact_mod_cast h1 0)
    | succ k ih =>
      rw [pow_succ']
      have hstep := hno k
      have hmul := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 + θ)
      linarith
  let s : ℕ := max 1 (Nat.ceil (1 / θ))
  have hs_ge : 1 / θ ≤ (s : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
  have hs_pow : (2 : ℝ) ≤ (1 + θ) ^ s := by
    have hb := bernoulli_pow_ge θ hθ.le s
    have hmul : 1 ≤ (s : ℝ) * θ := by
      have h := mul_le_mul_of_nonneg_right hs_ge hθ.le
      rwa [one_div_mul_cancel hθ.ne'] at h
    linarith
  let C : ℕ := s * (M + 1) + 1
  let q : ℕ := 2 * C + 2
  let J : ℕ := s * (M + 1) * (q + 1)
  have hJ_lt : J + 1 < 2 ^ (q + 1) := by
    have hsq := nat_sq_le_two_pow_succ q
    have h1' : J + 1 ≤ C * (q + 1) := by dsimp [J, C]; nlinarith
    have h2' : C * (q + 1) < q ^ 2 := by dsimp [q]; nlinarith
    omega
  have hpow_ge : ((2 ^ (q + 1) : ℕ) : ℝ) ^ (M + 1) ≤ (1 + θ) ^ J := by
    have hJeq : J = s * ((M + 1) * (q + 1)) := by dsimp [J]; ring
    rw [hJeq, pow_mul]
    have hge : (2 : ℝ) ^ ((M + 1) * (q + 1)) ≤ ((1 + θ) ^ s) ^ ((M + 1) * (q + 1)) :=
      pow_le_pow_left₀ (by norm_num) hs_pow _
    have hlhs : ((2 ^ (q + 1) : ℕ) : ℝ) ^ (M + 1) = (2 : ℝ) ^ ((M + 1) * (q + 1)) := by
      push_cast; rw [← pow_mul, mul_comm]
    linarith
  have hJ_lt_real : ((J + 1 : ℕ) : ℝ) < ((2 ^ (q + 1) : ℕ) : ℝ) := by exact_mod_cast hJ_lt
  have hupper : (d J : ℝ) ≤ ((J + 1 : ℕ) : ℝ) ^ M := by exact_mod_cast hpoly J
  have hbase_gt1 : (1 : ℝ) < ((2 ^ (q + 1) : ℕ) : ℝ) := by
    have : 1 < 2 ^ (q + 1) := by
      have h2 : 2 ≤ 2 ^ (q + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (q + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact_mod_cast this
  have hstrict : ((J + 1 : ℕ) : ℝ) ^ M < ((2 ^ (q + 1) : ℕ) : ℝ) ^ (M + 1) := by
    set B : ℝ := ((2 ^ (q + 1) : ℕ) : ℝ)
    have h1' : ((J + 1 : ℕ) : ℝ) ^ M ≤ B ^ M :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hJ_lt_real.le M
    have h2' : B ^ M < B ^ (M + 1) := by
      rw [pow_succ]
      have hp : (0 : ℝ) < B ^ M := by positivity
      nlinarith
    linarith
  linarith [hgrow J]

private lemma geom_sum_mul_local (R : ℝ) (m : ℕ) :
    (∑ k ∈ Finset.range m, R ^ k) * (R - 1) = R ^ m - 1 := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

/-- **Root Theorem 9 (`m1_leading_digit_radix_gap` — Thm M1.1 v2.1)**:
For real radix `R ≥ 2 + 2 * diam / sep` (`sep > 0, diam ≥ 0`), if `a : Fin p → ℝ` vanishes
above `rMax`, has `sep ≤ |a rMax|`, and `|a r| ≤ diam` for `r < rMax`, then
`sep / 2 < |∑ r : Fin p, R ^ r.val * a r|`. -/
theorem m1_leading_digit_radix_gap {p : ℕ} {R sep diam : ℝ}
    (hsep : 0 < sep) (hdiam : 0 ≤ diam) (hR : 2 + 2 * diam / sep ≤ R)
    (a : Fin p → ℝ) (rMax : Fin p)
    (hzero : ∀ r : Fin p, rMax < r → a r = 0)
    (hlead : sep ≤ |a rMax|)
    (hlow : ∀ r : Fin p, r < rMax → |a r| ≤ diam) :
    sep / 2 < |∑ r : Fin p, R ^ r.val * a r| := by
  classical
  have hR_ge2 : 2 ≤ R := by
    have : 0 ≤ 2 * diam / sep := by positivity
    linarith
  have hR1 : 0 < R - 1 := by linarith
  let lowSet : Finset (Fin p) := Finset.univ.filter (fun r => r < rMax)
  have hsplit : ∑ r : Fin p, R ^ r.val * a r =
      R ^ rMax.val * a rMax + ∑ r ∈ lowSet, R ^ r.val * a r := by
    have hsub : insert rMax lowSet ⊆ Finset.univ := Finset.subset_univ _
    have hzero_out : ∀ r ∈ (Finset.univ : Finset (Fin p)),
        r ∉ insert rMax lowSet → R ^ r.val * a r = 0 := by
      intro r _ hr
      rw [Finset.mem_insert, not_or] at hr
      have hne : r ≠ rMax := hr.1
      have hnotlt : ¬ r < rMax := by simpa [lowSet] using hr.2
      have hgt : rMax < r := lt_of_le_of_ne (le_of_not_gt hnotlt) hne.symm
      rw [hzero r hgt, mul_zero]
    rw [← Finset.sum_subset hsub hzero_out]
    have hnotmem : rMax ∉ lowSet := by simp [lowSet]
    rw [Finset.sum_insert hnotmem]
  have htail_le : |∑ r ∈ lowSet, R ^ r.val * a r| ≤ diam * ∑ k ∈ Finset.range rMax.val, R ^ k := by
    have h1 : |∑ r ∈ lowSet, R ^ r.val * a r| ≤ ∑ r ∈ lowSet, |R ^ r.val * a r| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ r ∈ lowSet, |R ^ r.val * a r| ≤ ∑ r ∈ lowSet, diam * R ^ r.val := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hrlt : r < rMax := (Finset.mem_filter.mp hr).2
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ R ^ r.val)]
      have h := mul_le_mul_of_nonneg_left (hlow r hrlt) (by positivity : 0 ≤ R ^ r.val)
      linarith
    have h3 : ∑ r ∈ lowSet, diam * R ^ r.val = diam * ∑ k ∈ Finset.range rMax.val, R ^ k := by
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_nbij (fun r => r.val) ?_ ?_ ?_ ?_
      · intro r hr
        exact Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hr).2)
      · intro r1 _ r2 _ hEq
        exact Fin.ext hEq
      · intro k hk
        have hkl : k < rMax.val := Finset.mem_range.mp hk
        exact ⟨⟨k, lt_trans hkl rMax.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkl⟩, rfl⟩
      · intro _ _; rfl
    linarith
  have hgeom : (∑ k ∈ Finset.range rMax.val, R ^ k) * (R - 1) = R ^ rMax.val - 1 :=
    geom_sum_mul_local R rMax.val
  have htail_strict : diam * ∑ k ∈ Finset.range rMax.val, R ^ k < (sep / 2) * R ^ rMax.val := by
    have hdiam_le : diam ≤ (sep / 2) * (R - 2) := by
      have h1 : 2 * diam / sep ≤ R - 2 := by linarith
      have h2 := (div_le_iff₀ hsep).mp h1
      linarith
    have hprod : (diam * ∑ k ∈ Finset.range rMax.val, R ^ k) * (R - 1) <
        ((sep / 2) * R ^ rMax.val) * (R - 1) := by
      have hl : (diam * ∑ k ∈ Finset.range rMax.val, R ^ k) * (R - 1) =
          diam * (R ^ rMax.val - 1) := by rw [mul_assoc, hgeom]
      rw [hl]
      have hRp : 0 < R ^ rMax.val := by positivity
      have h1 : diam * (R ^ rMax.val - 1) ≤ diam * R ^ rMax.val := by nlinarith
      have h2 : diam * R ^ rMax.val ≤ (sep / 2) * (R - 2) * R ^ rMax.val :=
        mul_le_mul_of_nonneg_right hdiam_le hRp.le
      nlinarith
    exact lt_of_mul_lt_mul_right hprod hR1.le
  have hrev : |R ^ rMax.val * a rMax| - |∑ r ∈ lowSet, R ^ r.val * a r| ≤
      |R ^ rMax.val * a rMax + ∑ r ∈ lowSet, R ^ r.val * a r| := by
    have h := abs_sub_abs_le_abs_sub (R ^ rMax.val * a rMax) (-(∑ r ∈ lowSet, R ^ r.val * a r))
    rw [sub_neg_eq_add, abs_neg] at h
    exact h
  have hlead_scaled : sep * R ^ rMax.val ≤ |R ^ rMax.val * a rMax| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ R ^ rMax.val)]
    have h := mul_le_mul_of_nonneg_left hlead (by positivity : 0 ≤ R ^ rMax.val)
    linarith
  have hRpow_ge1 : (1 : ℝ) ≤ R ^ rMax.val := one_le_pow₀ (by linarith)
  rw [hsplit]
  nlinarith

private lemma nat_sq_ne_two_mul_sq : ∀ n : ℕ, ∀ a b : ℕ, a + b ≤ n → a ^ 2 = 2 * b ^ 2 → a = 0 ∧ b = 0 := by
  intro n
  induction n with
  | zero =>
    intro a b hle _
    omega
  | succ k ih =>
    intro a b hle hEq
    by_cases ha0 : a = 0
    · subst ha0
      have hb0 : b = 0 := by nlinarith
      exact ⟨rfl, hb0⟩
    · have ha_even : a % 2 = 0 := by
        by_contra hodd
        have h1 : a % 2 = 1 := by omega
        have h2 : a ^ 2 = 2 * (2 * (a / 2) ^ 2 + 2 * (a / 2)) + 1 := by
          have hd : a = 2 * (a / 2) + 1 := by omega
          nlinarith
        omega
      let a' := a / 2
      have ha_eq : a = 2 * a' := by omega
      have hb_sq : b ^ 2 = 2 * a' ^ 2 := by rw [ha_eq] at hEq; nlinarith
      have hb_even : b % 2 = 0 := by
        by_contra hodd
        have h1 : b % 2 = 1 := by omega
        have h2 : b ^ 2 = 2 * (2 * (b / 2) ^ 2 + 2 * (b / 2)) + 1 := by
          have hd : b = 2 * (b / 2) + 1 := by omega
          nlinarith
        omega
      let b' := b / 2
      have hb_eq : b = 2 * b' := by omega
      have hrec : a' ^ 2 = 2 * b' ^ 2 := by rw [hb_eq] at hb_sq; nlinarith
      have hsum_le : a' + b' ≤ k := by omega
      have ⟨ha'0, hb'0⟩ := ih a' b' hsum_le hrec
      omega

/-- **Root Theorem 10 (`m1_sqrt2_pair_norm_gap` — Thm M1.3(1) `ℤ[√2]` norm lower bound)**:
For every nonzero integer pair `(p, q) ≠ (0, 0)` with `|p|, |q| ≤ m` (`0 ≤ m`):
`1 ≤ |p^2 - 2 q^2|` and `1 / ((1 + √2) m + 1) ≤ |p + q √2|`. -/
theorem m1_sqrt2_pair_norm_gap {p q : ℤ} {m : ℝ}
    (hne : p ≠ 0 ∨ q ≠ 0) (hp : |(p : ℝ)| ≤ m) (hq : |(q : ℝ)| ≤ m) :
    1 ≤ |p ^ 2 - 2 * q ^ 2| ∧
    1 / ((1 + Real.sqrt 2) * m + 1) ≤ |(p : ℝ) + (q : ℝ) * Real.sqrt 2| := by
  have hm_nn : 0 ≤ m := le_trans (abs_nonneg _) hp
  have hnz : p ^ 2 - 2 * q ^ 2 ≠ 0 := by
    intro h0
    have hnat_eq : p.natAbs ^ 2 = 2 * q.natAbs ^ 2 := by
      have hz : (p ^ 2 : ℤ) = 2 * q ^ 2 := by omega
      have hcast : ((p.natAbs ^ 2 : ℕ) : ℤ) = ((2 * q.natAbs ^ 2 : ℕ) : ℤ) := by
        push_cast
        rw [sq_abs, sq_abs]
        exact hz
      exact_mod_cast hcast
    have ⟨hp0, hq0⟩ := nat_sq_ne_two_mul_sq (p.natAbs + q.natAbs) p.natAbs q.natAbs le_rfl hnat_eq
    rcases hne with h | h
    · exact h (Int.natAbs_eq_zero.mp hp0)
    · exact h (Int.natAbs_eq_zero.mp hq0)
  have hnorm_int : 1 ≤ |p ^ 2 - 2 * q ^ 2| := Int.one_le_abs hnz
  refine ⟨hnorm_int, ?_⟩
  have hnorm_real : (1 : ℝ) ≤ |(p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2| := by exact_mod_cast hnorm_int
  have hprod : |(p : ℝ) + (q : ℝ) * Real.sqrt 2| * |(p : ℝ) - (q : ℝ) * Real.sqrt 2| =
      |(p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2| := by
    rw [← abs_mul]
    congr 1
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hconj : |(p : ℝ) - (q : ℝ) * Real.sqrt 2| ≤ (1 + Real.sqrt 2) * m + 1 := by
    have htri : |(p : ℝ) - (q : ℝ) * Real.sqrt 2| ≤ |(p : ℝ)| + |(q : ℝ) * Real.sqrt 2| :=
      abs_sub _ _
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)] at htri
    have hq_mul : |(q : ℝ)| * Real.sqrt 2 ≤ m * Real.sqrt 2 :=
      mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg 2)
    linarith
  have hden : 0 < (1 + Real.sqrt 2) * m + 1 := by positivity
  rw [div_le_iff₀ hden]
  have hmul : |(p : ℝ) + (q : ℝ) * Real.sqrt 2| * |(p : ℝ) - (q : ℝ) * Real.sqrt 2| ≤
      |(p : ℝ) + (q : ℝ) * Real.sqrt 2| * ((1 + Real.sqrt 2) * m + 1) :=
    mul_le_mul_of_nonneg_left hconj (abs_nonneg _)
  linarith

/-- **Root Theorem 11 (`m1_scube_constellation_admissible` — Thm M1.3(1) `#68`/`#70` `S_K^3` fix)**:
For `θ ≠ 0`, `D > 0`, `K > 0`, `M ≥ 4 * (2 + |θ|) * K / D`, and `(a, b, c), (a', b', c') ∈ [0, K/4]^3`
whose nonzero evaluations on the 5 forms `{x₁, x₂, x₁ + x₂, (θ - 1)x₁ - x₂, θ x₁}` exceed `D`:
the `S_K^3` constellation `C_K(a,b,c)` is strictly admissible (`S_i = S_i' ⇒ c_i = c_i'`) AND every
distinct evaluation among all 6 forms `{S₁, S₂, S₃, c₁, c₂, c₃}` is separated by `> D`. -/
theorem m1_scube_constellation_admissible {θ D K M a b c a' b' c' : ℝ}
    (hθ : θ ≠ 0) (hD : 0 < D) (hK : 0 < K) (hM : 4 * (2 + |θ|) * K / D ≤ M)
    (ha0 : 0 ≤ a) (ha1 : a ≤ K / 4) (hb0 : 0 ≤ b) (hb1 : b ≤ K / 4)
    (hc0 : 0 ≤ c) (hc1 : c ≤ K / 4)
    (ha'0 : 0 ≤ a') (ha'1 : a' ≤ K / 4) (hb'0 : 0 ≤ b') (hb'1 : b' ≤ K / 4)
    (hc'0 : 0 ≤ c') (hc'1 : c' ≤ K / 4)
    (hsep_a : a - a' ≠ 0 → D < |a - a'|)
    (hsep_b : b - b' ≠ 0 → D < |b - b'|)
    (hsep_c : c - c' ≠ 0 → D < |c - c'|)
    (hsep_ab : (a - a') + (b - b') ≠ 0 → D < |(a - a') + (b - b')|)
    (hsep_lin : (θ - 1) * (a - a') - (b - b') ≠ 0 → D < |(θ - 1) * (a - a') - (b - b')|)
    (hsep_tc : θ * (c - c') ≠ 0 → D < |θ * (c - c')|) :
    let c1 := M * (2 * K - a - b) + (3 * K - a - b - θ * c)
    let c2 := M * a + c
    let c3 := M * b + (a + b)
    let c1' := M * (2 * K - a' - b') + (3 * K - a' - b' - θ * c')
    let c2' := M * a' + c'
    let c3' := M * b' + (a' + b')
    let S1 := c2 + c3; let S1' := c2' + c3'
    let S2 := c1 + c3; let S2' := c1' + c3'
    let S3 := c1 + θ * c2; let S3' := c1' + θ * c2'
    (S1 = S1' → c1 = c1') ∧ (S1 ≠ S1' → D < |S1 - S1'|) ∧
    (S2 = S2' → c2 = c2') ∧ (S2 ≠ S2' → D < |S2 - S2'|) ∧
    (S3 = S3' → c3 = c3') ∧ (S3 ≠ S3' → D < |S3 - S3'|) ∧
    (c1 ≠ c1' → D < |c1 - c1'|) ∧
    (c2 ≠ c2' → D < |c2 - c2'|) ∧
    (c3 ≠ c3' → D < |c3 - c3'|) := by
  intro c1 c2 c3 c1' c2' c3' S1 S1' S2 S2' S3 S3'
  have hMD : 4 * (2 + |θ|) * K ≤ M * D := (div_le_iff₀ hD).mp hM
  have hM_pos : 0 < M := by
    have : 0 < 4 * (2 + |θ|) * K := by positivity
    nlinarith
  have hda_bd : |a - a'| ≤ K / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdb_bd : |b - b'| ≤ K / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdc_bd : |c - c'| ≤ K / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdab_bd : |(a - a') + (b - b')| ≤ K / 2 := by
    linarith [abs_add_le (a - a') (b - b')]
  have hdtc_bd : |θ * (c - c')| ≤ |θ| * (K / 4) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdc_bd (abs_nonneg θ)
  have hdlin_bd : |(θ - 1) * (a - a') - (b - b')| ≤ (2 + |θ|) * (K / 4) := by
    have h1 : |(θ - 1) * (a - a') - (b - b')| ≤ |(θ - 1) * (a - a')| + |b - b'| := abs_sub _ _
    have h2 : |θ - 1| ≤ |θ| + 1 := by
      have := abs_sub θ 1; rw [abs_one] at this; exact this
    rw [abs_mul] at h1
    have h3 : |θ - 1| * |a - a'| ≤ (|θ| + 1) * (K / 4) :=
      mul_le_mul h2 hda_bd (abs_nonneg _) (by positivity)
    linarith
  -- Reusable triangle dominance lemma: if |X| > D and |Y| ≤ B with M*D - B > D, then |M*X + Y| > D
  have hdom : ∀ X Y : ℝ, D < |X| → |X| ≤ (2 + |θ|) * (K / 4) →
      |Y| ≤ (2 + |θ|) * (K / 4) → D < |M * X + Y| := by
    intro X Y hXD hXbd hYbd
    have hrev : |M * X| - |Y| ≤ |M * X + Y| := by
      have h := abs_sub_abs_le_abs_sub (M * X) (-Y)
      rw [sub_neg_eq_add, abs_neg] at h; exact h
    rw [abs_mul, abs_of_pos hM_pos] at hrev
    have hMD' : M * D < M * |X| := mul_lt_mul_of_pos_left hXD hM_pos
    have hD_lt : D < (2 + |θ|) * (K / 4) := lt_of_lt_of_le hXD hXbd
    have hpos : 0 < (2 + |θ|) * K := by positivity
    linarith
  have hK4_le : K / 4 ≤ (2 + |θ|) * (K / 4) := by
    have : 0 ≤ |θ| * (K / 4) := by positivity
    linarith
  have hK2_le : K / 2 ≤ (2 + |θ|) * (K / 4) := by
    have : 0 ≤ |θ| * (K / 4) := by positivity
    linarith
  have hθK4_le : |θ| * (K / 4) ≤ (2 + |θ|) * (K / 4) := by linarith
  have hS1_diff : S1 - S1' = (M + 1) * ((a - a') + (b - b')) + (c - c') := by
    dsimp [S1, S1', c2, c3, c2', c3']; ring
  have hS2_diff : S2 - S2' = M * (-(a - a')) + (-(θ * (c - c'))) := by
    dsimp [S2, S2', c1, c3, c1', c3']; ring
  have hS3_diff : S3 - S3' = M * ((θ - 1) * (a - a') - (b - b')) + (-((a - a') + (b - b'))) := by
    dsimp [S3, S3', c1, c2, c1', c2']; ring
  have hc1_diff : c1 - c1' = M * (-((a - a') + (b - b'))) + (-((a - a') + (b - b')) - θ * (c - c')) := by
    dsimp [c1, c1']; ring
  have hc2_diff : c2 - c2' = M * (a - a') + (c - c') := by dsimp [c2, c2']; ring
  have hc3_diff : c3 - c3' = M * (b - b') + ((a - a') + (b - b')) := by dsimp [c3, c3']; ring
  have hS1_sep : S1 ≠ S1' → D < |S1 - S1'| := by
    intro hne
    by_cases hab : (a - a') + (b - b') = 0
    · have hcne : c - c' ≠ 0 := by
        intro hc0'
        apply hne
        have h0 : S1 - S1' = 0 := by rw [hS1_diff, hab, hc0']; ring
        exact sub_eq_zero.mp h0
      have hrew : S1 - S1' = c - c' := by rw [hS1_diff, hab]; ring
      rw [hrew]; exact hsep_c hcne
    · have hsep := hsep_ab hab
      have hrev : |(M + 1) * ((a - a') + (b - b'))| - |c - c'| ≤ |S1 - S1'| := by
        rw [hS1_diff]
        have h := abs_sub_abs_le_abs_sub ((M + 1) * ((a - a') + (b - b'))) (-(c - c'))
        rw [sub_neg_eq_add, abs_neg] at h; exact h
      rw [abs_mul, abs_of_pos (by linarith : 0 < M + 1)] at hrev
      have hmul : (M + 1) * D < (M + 1) * |(a - a') + (b - b')| :=
        mul_lt_mul_of_pos_left hsep (by linarith)
      have : 0 ≤ |θ| * K := by positivity
      linarith
  have hS2_sep : S2 ≠ S2' → D < |S2 - S2'| := by
    intro hne
    by_cases ha : a - a' = 0
    · have htcne : θ * (c - c') ≠ 0 := by
        intro h0
        apply hne
        have hs0 : S2 - S2' = 0 := by rw [hS2_diff, ha, h0]; ring
        exact sub_eq_zero.mp hs0
      have hrew : S2 - S2' = -(θ * (c - c')) := by rw [hS2_diff, ha]; ring
      rw [hrew, abs_neg]; exact hsep_tc htcne
    · rw [hS2_diff]
      apply hdom (-(a - a')) (-(θ * (c - c')))
      · rw [abs_neg]; exact hsep_a ha
      · rw [abs_neg]; exact le_trans hda_bd hK4_le
      · rw [abs_neg]; exact le_trans hdtc_bd hθK4_le
  have hS3_sep : S3 ≠ S3' → D < |S3 - S3'| := by
    intro hne
    by_cases hlin : (θ - 1) * (a - a') - (b - b') = 0
    · have habne : (a - a') + (b - b') ≠ 0 := by
        intro h0
        apply hne
        have hs0 : S3 - S3' = 0 := by rw [hS3_diff, hlin, h0]; ring
        exact sub_eq_zero.mp hs0
      have hrew : S3 - S3' = -((a - a') + (b - b')) := by rw [hS3_diff, hlin]; ring
      rw [hrew, abs_neg]; exact hsep_ab habne
    · rw [hS3_diff]
      apply hdom ((θ - 1) * (a - a') - (b - b')) (-((a - a') + (b - b')))
      · exact hsep_lin hlin
      · exact hdlin_bd
      · rw [abs_neg]; exact le_trans hdab_bd hK2_le
  refine ⟨?_, hS1_sep, ?_, hS2_sep, ?_, hS3_sep, ?_, ?_, ?_⟩
  · -- S1 = S1' → c1 = c1'
    intro hEq
    have hab : (a - a') + (b - b') = 0 := by
      by_contra hne
      have hsep := hsep_ab hne
      have h0 : S1 - S1' = 0 := sub_eq_zero.mpr hEq
      have hrev : |(M + 1) * ((a - a') + (b - b'))| - |c - c'| ≤ |S1 - S1'| := by
        rw [hS1_diff]
        have h := abs_sub_abs_le_abs_sub ((M + 1) * ((a - a') + (b - b'))) (-(c - c'))
        rw [sub_neg_eq_add, abs_neg] at h; exact h
      rw [h0, abs_zero, abs_mul, abs_of_pos (by linarith : 0 < M + 1)] at hrev
      have hmul : (M + 1) * D < (M + 1) * |(a - a') + (b - b')| :=
        mul_lt_mul_of_pos_left hsep (by linarith)
      have : 0 ≤ |θ| * K := by positivity
      linarith
    have hc : c - c' = 0 := by
      have h0 : S1 - S1' = 0 := sub_eq_zero.mpr hEq
      rw [hS1_diff, hab] at h0; linarith
    have hdiff0 : c1 - c1' = 0 := by rw [hc1_diff, hab, hc]; ring
    linarith
  · -- S2 = S2' → c2 = c2'
    intro hEq
    have ha : a - a' = 0 := by
      by_contra hne
      have hpos := hdom (-(a - a')) (-(θ * (c - c')))
        (by rw [abs_neg]; exact hsep_a hne)
        (by rw [abs_neg]; exact le_trans hda_bd hK4_le)
        (by rw [abs_neg]; exact le_trans hdtc_bd hθK4_le)
      rw [← hS2_diff, sub_eq_zero.mpr hEq, abs_zero] at hpos
      linarith
    have htc : θ * (c - c') = 0 := by
      have h0 : S2 - S2' = 0 := sub_eq_zero.mpr hEq
      rw [hS2_diff, ha] at h0; linarith
    have hc : c - c' = 0 := (mul_eq_zero.mp htc).resolve_left hθ
    have hdiff0 : c2 - c2' = 0 := by rw [hc2_diff, ha, hc]; ring
    linarith
  · -- S3 = S3' → c3 = c3'
    intro hEq
    have hlin : (θ - 1) * (a - a') - (b - b') = 0 := by
      by_contra hne
      have hpos := hdom ((θ - 1) * (a - a') - (b - b')) (-((a - a') + (b - b')))
        (hsep_lin hne) hdlin_bd
        (by rw [abs_neg]; exact le_trans hdab_bd hK2_le)
      rw [← hS3_diff, sub_eq_zero.mpr hEq, abs_zero] at hpos
      linarith
    have hab : (a - a') + (b - b') = 0 := by
      have h0 : S3 - S3' = 0 := sub_eq_zero.mpr hEq
      rw [hS3_diff, hlin] at h0; linarith
    have hθa : θ * (a - a') = 0 := by linarith
    have ha : a - a' = 0 := (mul_eq_zero.mp hθa).resolve_left hθ
    have hb : b - b' = 0 := by linarith
    have hdiff0 : c3 - c3' = 0 := by rw [hc3_diff, ha, hb]; ring
    linarith
  · -- c1 ≠ c1' → D < |c1 - c1'|
    intro hne
    by_cases hab : (a - a') + (b - b') = 0
    · have htcne : θ * (c - c') ≠ 0 := by
        intro h0
        apply hne
        have hs0 : c1 - c1' = 0 := by rw [hc1_diff, hab, h0]; ring
        exact sub_eq_zero.mp hs0
      have hrew : c1 - c1' = -(θ * (c - c')) := by rw [hc1_diff, hab]; ring
      rw [hrew, abs_neg]; exact hsep_tc htcne
    · rw [hc1_diff]
      have hY : |-((a - a') + (b - b')) - θ * (c - c')| ≤ (2 + |θ|) * (K / 4) := by
        have h1 : |-((a - a') + (b - b')) - θ * (c - c')| ≤
            |-((a - a') + (b - b'))| + |θ * (c - c')| := abs_sub _ _
        rw [abs_neg] at h1
        linarith
      apply hdom (-((a - a') + (b - b'))) (-((a - a') + (b - b')) - θ * (c - c'))
      · rw [abs_neg]; exact hsep_ab hab
      · rw [abs_neg]; exact le_trans hdab_bd hK2_le
      · exact hY
  · -- c2 ≠ c2' → D < |c2 - c2'|
    intro hne
    by_cases ha : a - a' = 0
    · have hcne : c - c' ≠ 0 := by
        intro h0
        apply hne
        have hs0 : c2 - c2' = 0 := by rw [hc2_diff, ha, h0]; ring
        exact sub_eq_zero.mp hs0
      have hrew : c2 - c2' = c - c' := by rw [hc2_diff, ha]; ring
      rw [hrew]; exact hsep_c hcne
    · rw [hc2_diff]
      exact hdom (a - a') (c - c') (hsep_a ha) (le_trans hda_bd hK4_le) (le_trans hdc_bd hK4_le)
  · -- c3 ≠ c3' → D < |c3 - c3'|
    intro hne
    by_cases hb : b - b' = 0
    · have hane : a - a' ≠ 0 := by
        intro h0
        apply hne
        have hs0 : c3 - c3' = 0 := by rw [hc3_diff, hb, h0]; ring
        exact sub_eq_zero.mp hs0
      have hrew : c3 - c3' = a - a' := by rw [hc3_diff, hb]; ring
      rw [hrew]; exact hsep_a hane
    · rw [hc3_diff]
      exact hdom (b - b') ((a - a') + (b - b')) (hsep_b hb) (le_trans hdb_bd hK4_le)
        (le_trans hdab_bd hK2_le)

/-! ## Section 3: M2 — Continuum Slope-`1` Closure Kernels (100% Fourier-Free) -/

/-- Unified 3-parameter joint curvature-noise lower-bound exponent `θ_LB(α, η)`. -/
noncomputable def thetaLB (α η : ℝ) : ℝ :=
  if η ≤ 0 then 1
  else if η ≤ 1 then
    if α < η / 2 then 1 - η / 4 - α / 2 else 1 - η / 2
  else
    1 / 2 + max 0 (1 / 4 - α / 2)

/-- Prior baseline `(G9)` separate-max lower-bound exponent `θ_G9(α, η)`. -/
noncomputable def thetaG9 (α η : ℝ) : ℝ :=
  max (1 / 2 + max 0 (1 / 4 - α / 2)) (1 - η / 2)

/-- **Root Theorem 12 (`m2_joint_exponent_beats_g9` — Thm M2.2)**:
`thetaG9 ≤ thetaLB` everywhere, strict improvement on `{0 < η < 1, 0 ≤ α < η/2}`, and exact
benchmark values `7/8, 5/8, 3/4`. -/
theorem m2_joint_exponent_beats_g9 :
    (∀ α η : ℝ, 0 ≤ α → 0 ≤ η → thetaG9 α η ≤ thetaLB α η) ∧
    (∀ α η : ℝ, 0 < η → η < 1 → 0 ≤ α → α < η / 2 → thetaG9 α η < thetaLB α η) ∧
    (thetaLB 0 (1 / 2) = 7 / 8 ∧ thetaLB (1 / 4) 1 = 5 / 8 ∧ thetaLB 0 1 = 3 / 4) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α η hα hη
    unfold thetaG9 thetaLB
    by_cases hη0 : η ≤ 0
    · have h0 : η = 0 := le_antisymm hη0 hη
      subst h0
      simp only [le_refl, ↓reduceIte]
      have hm : max (0 : ℝ) (1 / 4 - α / 2) ≤ 1 / 2 := max_le (by linarith) (by linarith)
      exact max_le (by linarith) (by linarith)
    · simp only [hη0, ↓reduceIte]
      by_cases hη1 : η ≤ 1
      · simp only [hη1, ↓reduceIte]
        by_cases hαη : α < η / 2
        · simp only [hαη, ↓reduceIte]
          refine max_le ?_ (by linarith)
          have hm : max (0 : ℝ) (1 / 4 - α / 2) ≤ 1 / 2 - η / 4 - α / 2 :=
            max_le (by linarith) (by linarith)
          linarith
        · simp only [hαη, ↓reduceIte]
          refine max_le ?_ le_rfl
          have hm : max (0 : ℝ) (1 / 4 - α / 2) ≤ 1 / 2 - η / 2 :=
            max_le (by linarith) (by linarith)
          linarith
      · simp only [hη1, ↓reduceIte]
        refine max_le le_rfl ?_
        have hnn : (0 : ℝ) ≤ max 0 (1 / 4 - α / 2) := le_max_left _ _
        linarith
  · intro α η hη0 hη1 hα hαη
    unfold thetaG9 thetaLB
    have hnot0 : ¬(η ≤ 0) := not_le.mpr hη0
    simp only [hnot0, hη1.le, hαη, ↓reduceIte]
    refine max_lt ?_ (by linarith)
    have hm : max (0 : ℝ) (1 / 4 - α / 2) < 1 / 2 - η / 4 - α / 2 :=
      max_lt (by linarith) (by linarith)
    linarith
  · unfold thetaLB; norm_num

/-- **Root Theorem 13 (`m2_boundary_kappa_small_budget` — Thm M2.3 Boundary Constant Trap)**:
At `σ = r / 10` (`r > 0`), both the orthogonal variance budget `(3σ)² + (0.6 r)² = 0.45 r² < r²`
and the worst-case sum `(3σ + 0.6 r)² = 0.81 r² < r²` stay strictly below `r²`. -/
theorem m2_boundary_kappa_small_budget {r : ℝ} (hr : 0 < r) :
    let σ := r / 10
    (3 * σ) ^ 2 + (3 / 5 * r) ^ 2 = 9 / 20 * r ^ 2 ∧
    (3 * σ) ^ 2 + (3 / 5 * r) ^ 2 < r ^ 2 ∧
    (3 * σ + 3 / 5 * r) ^ 2 < r ^ 2 := by
  intro σ
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  refine ⟨by dsimp [σ]; ring, ?_, ?_⟩
  · dsimp [σ]; nlinarith
  · dsimp [σ]; nlinarith

/-- **Root Theorem 14 (`m2_joint_collision_vertical_offset` — Thm M2.1(1) geometric heart)**:
For `σ > 0`, `s₁ ∈ [i₁σ, (i₁+1)σ)`, `s₂ ∈ [i₂σ, (i₂+1)σ)`, `v₁ ∈ [j₁σ, (j₁+1)σ)`,
`v₂ ∈ [j₂σ, (j₂+1)σ)`, `a ∈ [0, 1]`, and `|(v₁ - a s₁) - (v₂ - a s₂)| ≤ σ`:
`|j₁ - j₂| ≤ |i₁ - i₂| + 2` (and a fortiori `|j₁ - j₂| ≤ |i₁ - i₂| + 3`). -/
theorem m2_joint_collision_vertical_offset {σ s1 s2 v1 v2 a : ℝ} {i1 i2 j1 j2 : ℤ}
    (hσ : 0 < σ)
    (hs1l : (i1 : ℝ) * σ ≤ s1) (hs1u : s1 < ((i1 : ℝ) + 1) * σ)
    (hs2l : (i2 : ℝ) * σ ≤ s2) (hs2u : s2 < ((i2 : ℝ) + 1) * σ)
    (hv1l : (j1 : ℝ) * σ ≤ v1) (hv1u : v1 < ((j1 : ℝ) + 1) * σ)
    (hv2l : (j2 : ℝ) * σ ≤ v2) (hv2u : v2 < ((j2 : ℝ) + 1) * σ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hcol : |(v1 - a * s1) - (v2 - a * s2)| ≤ σ) :
    |j1 - j2| ≤ |i1 - i2| + 2 ∧ |j1 - j2| ≤ |i1 - i2| + 3 := by
  have hv_le : |v1 - v2| ≤ |s1 - s2| + σ := by
    have hsplit : v1 - v2 = ((v1 - a * s1) - (v2 - a * s2)) + a * (s1 - s2) := by ring
    rw [hsplit]
    have htri := abs_add_le ((v1 - a * s1) - (v2 - a * s2)) (a * (s1 - s2))
    rw [abs_mul, abs_of_nonneg ha0] at htri
    have ha_mul : a * |s1 - s2| ≤ 1 * |s1 - s2| := mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
    linarith
  have hs_lt : |s1 - s2| < ((|i1 - i2| : ℤ) + 1 : ℝ) * σ := by
    have h1 : s1 - s2 < ((i1 - i2 : ℤ) + 1 : ℝ) * σ := by push_cast; linarith
    have h2 : s2 - s1 < ((i2 - i1 : ℤ) + 1 : ℝ) * σ := by push_cast; linarith
    have hle1 : ((i1 - i2 : ℤ) : ℝ) ≤ ((|i1 - i2| : ℤ) : ℝ) := by exact_mod_cast le_abs_self (i1 - i2)
    have hle2 : ((i2 - i1 : ℤ) : ℝ) ≤ ((|i1 - i2| : ℤ) : ℝ) := by
      have : i2 - i1 = -(i1 - i2) := by ring
      rw [this]; exact_mod_cast neg_le_abs (i1 - i2)
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have hv_gt : (((|j1 - j2| : ℤ) : ℝ) - 1) * σ < |v1 - v2| := by
    have h1 : (((j1 - j2 : ℤ) : ℝ) - 1) * σ < v1 - v2 := by push_cast; linarith
    have h2 : (((j2 - j1 : ℤ) : ℝ) - 1) * σ < v2 - v1 := by push_cast; linarith
    rcases le_total j2 j1 with hj | hj
    · have habs : |j1 - j2| = j1 - j2 := abs_of_nonneg (by omega)
      rw [habs]
      exact lt_of_lt_of_le h1 (le_abs_self _)
    · have habs : |j1 - j2| = j2 - j1 := by
        rw [abs_of_nonpos (by omega)]; ring
      rw [habs]
      have : v2 - v1 ≤ |v1 - v2| := by
        have := neg_le_abs (v1 - v2); linarith
      exact lt_of_lt_of_le h2 this
  have hreal_lt : (((|j1 - j2| : ℤ) : ℝ) - 1) * σ < (((|i1 - i2| : ℤ) : ℝ) + 2) * σ := by
    linarith
  have hdiv : ((|j1 - j2| : ℤ) : ℝ) - 1 < ((|i1 - i2| : ℤ) : ℝ) + 2 :=
    lt_of_mul_lt_mul_right hreal_lt hσ.le
  have hint_lt : |j1 - j2| < |i1 - i2| + 3 := by
    have hcast : ((|j1 - j2| : ℤ) : ℝ) < ((|i1 - i2| + 3 : ℤ) : ℝ) := by
      rw [Int.cast_add, Int.cast_ofNat]
      linarith
    exact_mod_cast hcast
  exact ⟨by omega, by omega⟩

private lemma disjoint_Ico_sum_length_le {ι : Type*} :
    ∀ (n : ℕ) (s : Finset ι) (_ : s.card = n) (a b : ι → ℝ) (L R : ℝ),
      L ≤ R →
      (∀ i ∈ s, L ≤ a i ∧ a i < b i ∧ b i ≤ R) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Set.Ico (a i) (b i)) (Set.Ico (a j) (b j))) →
      ∑ i ∈ s, (b i - a i) ≤ R - L := by
  classical
  intro n
  induction n with
  | zero =>
    intro s hcard _ _ L R hLR _ _
    rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]
    linarith
  | succ k ih =>
    intro s hcard a b L R hLR hsub hdisj
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨iMax, hiMax_mem, hiMax_max⟩ := Finset.exists_max_image s a hne
    have hcard_erase : (s.erase iMax).card = k := by
      rw [Finset.card_erase_of_mem hiMax_mem, hcard]; omega
    have hsub_erase : ∀ j ∈ s.erase iMax, L ≤ a j ∧ a j < b j ∧ b j ≤ a iMax := by
      intro j hj
      have hj_mem : j ∈ s := Finset.mem_of_mem_erase hj
      have hj_ne : j ≠ iMax := Finset.ne_of_mem_erase hj
      have hjb := hsub j hj_mem
      have hiMb := hsub iMax hiMax_mem
      have haj_le : a j ≤ a iMax := hiMax_max j hj_mem
      have hbj_le : b j ≤ a iMax := by
        by_contra hgt
        push Not at hgt
        have hmem_j : a iMax ∈ Set.Ico (a j) (b j) := ⟨haj_le, hgt⟩
        have hmem_i : a iMax ∈ Set.Ico (a iMax) (b iMax) := ⟨le_rfl, hiMb.2.1⟩
        exact Set.disjoint_left.mp (hdisj j hj_mem iMax hiMax_mem hj_ne) hmem_j hmem_i
      exact ⟨hjb.1, hjb.2.1, hbj_le⟩
    have hdisj_erase : ∀ i ∈ s.erase iMax, ∀ j ∈ s.erase iMax, i ≠ j →
        Disjoint (Set.Ico (a i) (b i)) (Set.Ico (a j) (b j)) := fun i hi j hj =>
      hdisj i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
    have hih := ih (s.erase iMax) hcard_erase a b L (a iMax) (hsub iMax hiMax_mem).1
      hsub_erase hdisj_erase
    rw [← Finset.add_sum_erase s (fun i => b i - a i) hiMax_mem]
    linarith [(hsub iMax hiMax_mem).2.2]

/-- **Root Theorem 15 (`m2_dyadic_maximal_disjoint_sum` — Thm M2.1(2) dyadic culling)**:
1. Any finite family of pairwise disjoint half-open subintervals `[a_i, b_i) ⊆ [0, 1]` has
   total length `∑ (b_i - a_i) ≤ 1`.
2. If every disjoint maximal interval has `μ_i < (b_i - a_i) / 8`, then `∑ μ_i ≤ 1 / 8`
   (and strictly `< 1 / 8` when `s.Nonempty`).
3. If every disjoint maximal interval has `μ_i ≤ 4 * bad_i`, then `∑ μ_i ≤ 4 * ∑ bad_i`. -/
theorem m2_dyadic_maximal_disjoint_sum {ι : Type*} (s : Finset ι) (a b μ bad : ι → ℝ)
    (hsub : ∀ i ∈ s, 0 ≤ a i ∧ a i < b i ∧ b i ≤ 1)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Set.Ico (a i) (b i)) (Set.Ico (a j) (b j))) :
    (∑ i ∈ s, (b i - a i) ≤ 1) ∧
    ((∀ i ∈ s, μ i < (b i - a i) / 8) →
      ∑ i ∈ s, μ i ≤ 1 / 8 ∧ (s.Nonempty → ∑ i ∈ s, μ i < 1 / 8)) ∧
    ((∀ i ∈ s, μ i ≤ 4 * bad i) → ∑ i ∈ s, μ i ≤ 4 * ∑ i ∈ s, bad i) := by
  have hlen : ∑ i ∈ s, (b i - a i) ≤ 1 := by
    have h := disjoint_Ico_sum_length_le s.card s rfl a b 0 1 (by norm_num) hsub hdisj
    linarith
  refine ⟨hlen, ?_, ?_⟩
  · intro hμ
    have hle : ∑ i ∈ s, μ i ≤ (∑ i ∈ s, (b i - a i)) / 8 := by
      have h1 : ∑ i ∈ s, μ i ≤ ∑ i ∈ s, (b i - a i) / 8 :=
        Finset.sum_le_sum fun i hi => (hμ i hi).le
      have h2 : ∑ i ∈ s, (b i - a i) / 8 = (∑ i ∈ s, (b i - a i)) / 8 := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
      linarith
    refine ⟨by linarith, fun hne => ?_⟩
    have hlt : ∑ i ∈ s, μ i < ∑ i ∈ s, (b i - a i) / 8 :=
      Finset.sum_lt_sum_of_nonempty hne hμ
    have h2 : ∑ i ∈ s, (b i - a i) / 8 = (∑ i ∈ s, (b i - a i)) / 8 := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
    linarith
  · intro hbad
    calc ∑ i ∈ s, μ i ≤ ∑ i ∈ s, 4 * bad i := Finset.sum_le_sum hbad
      _ = 4 * ∑ i ∈ s, bad i := (Finset.mul_sum _ _ _).symm

/-- **Root Theorem 16 (`m2_two_query_target_subtract` — Thm M2.1(2) algebraic heart)**:
For `F'_δ ≥ 1` (`|s - s'| ≤ |Fs - Fs'|`), two accurate target recoveries at `t, t'` force
`|t - t'| * |s - s'| ≤ |t - t'| * |Fs - Fs'| ≤ 2 * E`. -/
theorem m2_two_query_target_subtract {z z' t t' s s' Fs Fs' E : ℝ}
    (hF : |s - s'| ≤ |Fs - Fs'|)
    (ht : |(z - z') - t * (Fs - Fs')| ≤ E)
    (ht' : |(z - z') - t' * (Fs - Fs')| ≤ E) :
    |t - t'| * |s - s'| ≤ |t - t'| * |Fs - Fs'| ∧
    |t - t'| * |Fs - Fs'| ≤ 2 * E := by
  refine ⟨mul_le_mul_of_nonneg_left hF (abs_nonneg _), ?_⟩
  have hid : (t' - t) * (Fs - Fs') =
      ((z - z') - t * (Fs - Fs')) - ((z - z') - t' * (Fs - Fs')) := by ring
  have h1 : |(t' - t) * (Fs - Fs')| ≤ 2 * E := by
    rw [hid]
    exact le_trans (abs_sub _ _) (by linarith)
  rw [abs_mul, abs_sub_comm t' t] at h1
  exact h1

/-! ## Section 4: M3 — Unconditional `7/8` Closure Kernels -/

/-- **Root Theorem 17 (`m3_veronese_exponent_corrected` — Thm M3.2)**:
Exact Veronese exponent identity and `≤` upper bound. -/
theorem m3_veronese_exponent_corrected {D0 D1 M d η : ℝ}
    (hD1 : 0 < D1) (hM : 0 ≤ M) (hd : 0 ≤ d) (hη : 0 ≤ η)
    (hratio : D0 / D1 = (d + 1) / (d + 1 + M)) (hD1_ge : d + 1 + M ≤ D1) :
    (9 / 8 - D0 / (4 * (D1 + η)) = 7 / 8 + (D1 - D0 + η) / (4 * (D1 + η))) ∧
    (9 / 8 - D0 / (4 * (D1 + η)) ≤ 7 / 8 + (M + η) / (4 * (d + 1 + M + η))) := by
  have hd1M : 0 < d + 1 + M := by linarith
  have hD1η : 0 < D1 + η := by linarith
  have hd1Mη : 0 < d + 1 + M + η := by linarith
  have hD0_eq : D0 = D1 * (d + 1) / (d + 1 + M) := by
    have hm := congrArg (fun z => z * D1) hratio
    rw [div_mul_cancel₀ _ hD1.ne'] at hm
    linarith [show (d + 1) / (d + 1 + M) * D1 = D1 * (d + 1) / (d + 1 + M) by ring]
  refine ⟨?_, ?_⟩
  · field_simp [hD1η.ne']; ring
  · have hstep : 9 / 8 - D0 / (4 * (D1 + η)) = 7 / 8 + (D1 - D0 + η) / (4 * (D1 + η)) := by
      field_simp [hD1η.ne']; ring
    rw [hstep]
    have hfrac : (D1 - D0 + η) / (4 * (D1 + η)) ≤ (M + η) / (4 * (d + 1 + M + η)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), hD0_eq]
      have hdiff :
          (M + η) * (4 * (D1 + η)) -
            (D1 - D1 * (d + 1) / (d + 1 + M) + η) * (4 * (d + 1 + M + η)) =
            4 * η * (d + 1) * (D1 - (d + 1 + M)) / (d + 1 + M) := by
        field_simp [hd1M.ne']; ring
      have hnn : 0 ≤ 4 * η * (d + 1) * (D1 - (d + 1 + M)) / (d + 1 + M) := by
        have h1 : 0 ≤ D1 - (d + 1 + M) := by linarith
        positivity
      linarith
    linarith

/-- **Root Theorem 18 (`m3_mahler_uk_threshold`)**:
For `w ≥ 0`, `9/8 - k / (4 * (w + 1)) < 1 ↔ w < 2 * k - 1`. -/
theorem m3_mahler_uk_threshold {k w : ℝ} (hw : 0 ≤ w) :
    9 / 8 - k / (4 * (w + 1)) < 1 ↔ w < 2 * k - 1 := by
  have hden : 0 < 4 * (w + 1) := by linarith
  constructor <;> intro h
  · have h2 := (lt_div_iff₀ hden).mp (by linarith : 1 / 8 < k / (4 * (w + 1)))
    linarith
  · have h1 := (lt_div_iff₀ hden).mpr (by linarith : (1 / 8 : ℝ) * (4 * (w + 1)) < k)
    linarith

/-- **Root Theorem 19 (`m3_reader_complexity_corrected` — Thm M3.2(2))**:
From `b ≥ Lε - 4 logK - C` at `b = β * Lε`: `((1 - β) / 4) * Lε - C / 4 ≤ logK`
(giving exponent `1/32` at `β = 7/8`). -/
theorem m3_reader_complexity_corrected {β Lε logK C : ℝ}
    (hb : β * Lε ≥ Lε - 4 * logK - C) :
    ((1 - β) / 4) * Lε - C / 4 ≤ logK := by
  linarith

/-- **Root Theorem 20 (`m3_vertical_replication_gap` — Thm M3.1 v2.1)**:
For `h ≥ 0`, `p, p', q, q' ∈ [0, h/4]`, `t ∈ [0, 1]`, and integers `j ≠ j'`, vertical
`z`-replication separates distinct blocks by at least `(5/2) * h`. -/
theorem m3_vertical_replication_gap {h p p' q q' t : ℝ} {j j' : ℤ}
    (hh : 0 ≤ h)
    (hp0 : 0 ≤ p) (hp1 : p ≤ h / 4) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ h / 4)
    (hq0 : 0 ≤ q) (hq1 : q ≤ h / 4) (hq'0 : 0 ≤ q') (hq'1 : q' ≤ h / 4)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hjj' : j ≠ j') :
    (5 / 2 : ℝ) * h ≤ |(q + 3 * h * (j : ℝ) - t * p) - (q' + 3 * h * (j' : ℝ) - t * p')| := by
  have h1 : (1 : ℝ) ≤ |(j : ℝ) - (j' : ℝ)| := by
    have hint : 1 ≤ |j - j'| := Int.one_le_abs (sub_ne_zero.mpr hjj')
    exact_mod_cast hint
  have hrem : |(q - q') - t * (p - p')| ≤ h / 2 := by
    have hq_le : |q - q'| ≤ h / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hp_le : |p - p'| ≤ h / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    have htri : |(q - q') - t * (p - p')| ≤ |q - q'| + |t * (p - p')| := abs_sub _ _
    rw [abs_mul, abs_of_nonneg ht0] at htri
    have htp : t * |p - p'| ≤ 1 * (h / 4) := mul_le_mul ht1 hp_le (abs_nonneg _) (by norm_num)
    linarith
  have hsplit : (q + 3 * h * (j : ℝ) - t * p) - (q' + 3 * h * (j' : ℝ) - t * p') =
      3 * h * ((j : ℝ) - (j' : ℝ)) + ((q - q') - t * (p - p')) := by ring
  rw [hsplit]
  have hrev : |3 * h * ((j : ℝ) - (j' : ℝ))| - |(q - q') - t * (p - p')| ≤
      |3 * h * ((j : ℝ) - (j' : ℝ)) + ((q - q') - t * (p - p'))| := by
    have h := abs_sub_abs_le_abs_sub (3 * h * ((j : ℝ) - (j' : ℝ))) (-((q - q') - t * (p - p')))
    rw [sub_neg_eq_add, abs_neg] at h
    exact h
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 3 * h)] at hrev
  have h3h : 3 * h ≤ 3 * h * |(j : ℝ) - (j' : ℝ)| := by nlinarith
  linarith

/-- **Root Theorem 21 (`m3_quarter_slope_readout_identity` — Thm M3.1 v2.1)**:
With `c = 1/4`, `w = v - c z`, `a = c t F'₀`, `d₀ = F₀ - F'₀ s₀`, and `F_s = F'₀ s + d₀ + R_s`:
1. Exact linear readout identity:
   `((v - a s + σ Z) - w_hat) / c - t d₀ = (z - t F_s) + t R_s + 4 (w - w_hat) + 4 σ Z`.
2. Action legality: `t ∈ [0, 1] ∧ F'₀ ∈ [2, 3] ⇒ a ∈ [0, 3/4] ⊆ [0, 1]`. -/
theorem m3_quarter_slope_readout_identity (v z w_hat t F0 F'0 s s0 Rs σ Z : ℝ) :
    let c : ℝ := 1 / 4
    let w : ℝ := v - c * z
    let a : ℝ := c * t * F'0
    let d0 : ℝ := F0 - F'0 * s0
    let Fs : ℝ := F'0 * s + d0 + Rs
    (((v - a * s + σ * Z) - w_hat) / c - t * d0 =
      (z - t * Fs) + t * Rs + 4 * (w - w_hat) + 4 * σ * Z) ∧
    (0 ≤ t → t ≤ 1 → 2 ≤ F'0 → F'0 ≤ 3 → 0 ≤ a ∧ a ≤ 3 / 4 ∧ a ≤ 1) := by
  intro c w a d0 Fs
  refine ⟨by dsimp [c, w, a, d0, Fs]; ring, fun ht0 ht1 hF2 hF3 => ?_⟩
  dsimp [c, a]
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-! ## Section 5: Standard Kernel Axiom Audit (All 21 Root Theorems) -/

#print axioms m4_coset_bad_event_linear_bound
#print axioms m4_endpoint_coupling_and_strip_kernel
#print axioms m4_tail_gaussian_exp_bound
#print axioms m4_two_point_strip_barrier
#print axioms m1_fiber_cs_bound
#print axioms m1_liouville_plateau_exact
#print axioms m1_continued_fraction_floor_shift
#print axioms m1_monomial_span_slow_step
#print axioms m1_leading_digit_radix_gap
#print axioms m1_sqrt2_pair_norm_gap
#print axioms m1_scube_constellation_admissible
#print axioms m2_joint_exponent_beats_g9
#print axioms m2_boundary_kappa_small_budget
#print axioms m2_joint_collision_vertical_offset
#print axioms m2_dyadic_maximal_disjoint_sum
#print axioms m2_two_query_target_subtract
#print axioms m3_veronese_exponent_corrected
#print axioms m3_mahler_uk_threshold
#print axioms m3_reader_complexity_corrected
#print axioms m3_vertical_replication_gap
#print axioms m3_quarter_slope_readout_identity

end Stage8Math.M1M4Frontier
