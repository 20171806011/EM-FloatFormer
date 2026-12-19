import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# EM-FloatFormer Stage 22 Additive Cloud-CI Formalization (`Stage22_CFO_Unwrap`)

Strictly additive Lean 4.36.0 (`mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
formalization complementing frozen `Stage22_CFO_NonDeg.lean` (do not modify the frozen file).
Targets `-DwarningAsError=true` and strict 1:1 transitive kernel audit against
`{propext, Classical.choice, Quot.sound}` with zero `sorry`, `admit`, `axiom`,
`native_decide`, or `bv_decide`.

## Public Theorems

### Paper A Flagship Theorems (`T1`–`T6` + Zero-Slip Margin)
1. `two_half_complex_alias_iff` — exact complex two-half wrapping alias lattice
   `g' = g + k * π / Δτ`, pairwise uniqueness under `|g' - g| < π / |Δτ|`, and the
   Stage 20C `W = 512, Δτ = 128` wrapping gap `π / 128 < 0.05`.
2. `wrapped_phase_zero_slip_margin` — principal-branch wrapping `wrapAngle` and finite
   noise separation margin `|ε| < π - 2 * Δτ * ν_admit` (giving `π - 2 > 1.1415` at
   `g = 4, W = 512, Δτ = 128`).
3. `full_burst_mf_global_identifiability` — explicit flat-fading non-vanishing pilot
   hypothesis `∀ t, p t ≠ 0` uniquely identifying `(ν, q, Δφ)` globally over `[-π, π)² × {±1}`
   and consecutive-lag uniqueness of `exp(i * ω)` and `ω ∈ (-π, π]`.
4. `mf_8w_grid_branch_margin_and_concavity` — for all even `W = 2 * H ≥ 16`, exact
   nearest `8W`-FFT grid lower bound `c₀ = 1 - (π / 16)² / 6 ∈ (0.993574, 0.993575)`,
   uniform wrong-branch ceiling `‖S(δ, -1)‖ ≤ (3 / 4) * W`, `ℓ₂` lock-in radius `> 0.121787`,
   contrast floor `> 0.274`, and strict concavity `J''(δ) < 0` (`> 74×` margin).
5. `b2_ksubset_component_homomorphism` — additive subgroup / component-sum homomorphism
   theorem across all `2^6 = 64` undirected edge subsets of `K₄(ℤ₄)` for `comp1`
   (`r = k(0→1) + k(2→3) + d`), proving the exact `23 / 1 / 40` partition (`0 / 1 / 2` bits),
   unique 1-bit subset `M₃ = {(0,2),(1,3)}`, exact 2-bit rewiring `M₂ = {(0,3),(2,1)}`
   (plus orientation-matched identity `k(0→2) + k(3→1) = k(0→1) + k(3→2)`), and general
   `FourDistinct` rewiring.
6. `discrete_coboundary_blindness` — `ℤ₄` coboundary shifts preserve `100%` of triangle
   cocycle closures (`w_ij + w_jl + w_li = 0 mod 4`) while shifting every cross-gauge edge
   strictly off truth (`0%` truth on non-constant node-gauge shifts).
7. `em2_k4_holonomy_contraction_factor` — exact 2-layer linearized `EM2` contraction factor
   `((1 - 2 * μ) / (1 + 2 * μ))²` (`μ = α / (3 + τ_deg)`, matching `operators_s20c.py`),
   exact `α₀₁ = π` fixed-point sign preservation for `0 < 2 * μ < 1`, and at
   `α = 65 / 100, W = 512`, `0.157 < λ < 0.158 < 1 / 5` and `√2 * λ < 1 / 2`.

### Hardware Appendix & Coupling Proposition (`HW1`–`HW8` + `Prop. 1`)
8. `unitary_cfo_bargmann_invariance` — scalar and vector-valued global linear CFO / unitary
   phase invariance of the 3-point Bargmann triple `W_012`.
9. `centered_diff_cfo_real_holonomy_dichotomy` — centered symmetric differential CFO yields
   purely real Dirichlet inner products, forcing `Im(W) = 0` (`arg ∈ {0, π}` when `W ≠ 0`).
10. `dd_unit_cp0_holonomy_zero` — unit-modulus scalar / `ℂℙ⁰` hard-slice projection forces
    `Im(W_012) = 0` (and `W_012 = 1` on unit-modulus QPSK scalars).
11. `qpsk_3blk_pythagorean_witness` — exact 3-block QPSK vectors `v₀..v₃ ∈ ℂ³` giving
    `W_c(+) = (3 + 4i) / 27` vs `W_c(-) = (3 - 4i) / 27`, identical per-triangle modulus
    `5 / 27`, opposite `Im(W_c) = ±4 / 27`, and angular separation `2θ > 1.70 rad`.
12. `mf_wrong_branch_isi_perturbed` — triangle-inequality / real-part robustness under
    bounded pilot envelope perturbation `‖e‖_∞ ≤ ε_ISI`, proving strict branch separation
    iff `ε_ISI < (c₀ - 3 / 4) / (1 + c₀) ∈ (0.122179, 0.122180)`.
13. `dyadic_ladder_unwrapping` — general coprime CRT unwrapping with explicit `(256, 255)`
    instantiation (strictly doc-tagged **`HIGH_SNR_ONLY >= 30 dB`** due to `π / 256` AWGN
    margin) plus constant `π / 2`-margin dyadic lag-doubling ladder.
14. `q4_aliasing_and_aligned_start_blinding` — `exp(i * 2π) = 1` step-2 blinding at `ω = π`,
    4th-power `Q4` `k * π / 2` invariance, `4 ∣ st` aligned-start blinding, and concrete
    `shifted_by_i` `(512, 2049, 3586, 5635)` witness separating all 4 residue classes mod 4.
15. `s4_two_neg_two_pos_cfo_pairing_law` — exact `S₄` (`24` permutations) partition under
    `2-neg / 2-pos` CFO shifts: `four_distinct → (8, 0, 8, 8) / 24` (`8/24 = 1/3` strict
    pairing floor), `shared_node → (0, 16, 8, 0) / 24`, and `B1/AB` `sin(g/2) * cos(g/4) > 0`
    on `0 < g < 2π`.
16. `deterministic_frontend_host_prop1` — demoted Proposition 1 complementing frozen `22B-5`:
    exact `ε`-faithful / `η`-vulnerable lower bound `d * (1 - ε - η) ≤ Δ ≤ d`, constant-host
    collapse `γ_host = 0`, stochastic BF16 total-variation coupling bound, and same-page
    dual `FourDistinct` parity coupling `s₁ ≡ s₂ (mod 2)`.
-/

namespace Stage22_CFO_Unwrap

open scoped BigOperators

/-! ## Section 0: Shared Complex-Exponential, Analytic Taylor, and `π` Primitives -/

private lemma conj_exp_mul_I (θ : ℝ) :
    starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
  have h1 : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  rw [h1, h2]
  apply Complex.ext
  · simp only [Complex.conj_re, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · simp only [Complex.conj_im, Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

private lemma exp_real_mul_I_re (θ : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma exp_real_mul_I_im (θ : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma norm_exp_real_mul_I (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply, exp_real_mul_I_re, exp_real_mul_I_im]
  have hsq : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
    have h := Real.sin_sq_add_cos_sq θ
    nlinarith
  rw [hsq, Real.sqrt_one]

private lemma exp_two_pi_mul_I :
    Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
  have h2 : (2 * Real.pi : ℝ) = Real.pi + Real.pi := by ring
  rw [h2, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

private lemma exp_neg_two_pi_mul_I :
    Complex.exp (((-(2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
  have hprod :
      Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-(2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have hz :
        ((2 * Real.pi : ℝ) : ℂ) * Complex.I +
          ((-(2 * Real.pi) : ℝ) : ℂ) * Complex.I = 0 := by
      rw [Complex.ofReal_neg]
      ring
    rw [hz, Complex.exp_zero]
  rw [exp_two_pi_mul_I, one_mul] at hprod
  exact hprod

private lemma exp_nat_two_pi_mul_I : ∀ n : ℕ,
    Complex.exp ((((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1
  | 0 => by
      have h0 : (((0 : ℕ) : ℝ) * (2 * Real.pi) : ℝ) = 0 := by
        rw [Nat.cast_zero]
        ring
      rw [h0, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  | n + 1 => by
      have hstep : ((((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) : ℝ) =
          (n : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
        rw [Nat.cast_add, Nat.cast_one]
        ring
      rw [hstep, Complex.ofReal_add, add_mul, Complex.exp_add,
        exp_nat_two_pi_mul_I n, exp_two_pi_mul_I, one_mul]

private lemma exp_neg_nat_two_pi_mul_I : ∀ n : ℕ,
    Complex.exp ((((-(n : ℝ)) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1
  | 0 => by
      have h0 : ((-((0 : ℕ) : ℝ)) * (2 * Real.pi) : ℝ) = 0 := by
        rw [Nat.cast_zero]
        ring
      rw [h0, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  | n + 1 => by
      have hstep : ((-(((n + 1 : ℕ) : ℝ))) * (2 * Real.pi) : ℝ) =
          (-(n : ℝ)) * (2 * Real.pi) + (-(2 * Real.pi)) := by
        rw [Nat.cast_add, Nat.cast_one]
        ring
      rw [hstep, Complex.ofReal_add, add_mul, Complex.exp_add,
        exp_neg_nat_two_pi_mul_I n, exp_neg_two_pi_mul_I, one_mul]

private lemma exp_int_two_pi_mul_I (k : ℤ) :
    Complex.exp ((((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
  by_cases hk : 0 ≤ k
  · have hki : k = (k.natAbs : ℤ) := by omega
    rw [hki, Int.cast_natCast]
    exact exp_nat_two_pi_mul_I k.natAbs
  · have hki : k = -((k.natAbs : ℤ)) := by omega
    rw [hki, Int.cast_neg, Int.cast_natCast]
    exact exp_neg_nat_two_pi_mul_I k.natAbs

private lemma exp_real_mul_I_eq_one_iff (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) = 1 ↔ ∃ k : ℤ, θ = (k : ℝ) * (2 * Real.pi) := by
  constructor
  · intro h
    have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
    let k : ℤ := Int.floor (θ / (2 * Real.pi) + 1 / 2)
    let r : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have hlo_f : (k : ℝ) ≤ θ / (2 * Real.pi) + 1 / 2 := Int.floor_le _
    have hhi_f : θ / (2 * Real.pi) + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hlo_m : (k : ℝ) * (2 * Real.pi) ≤ (θ / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right hlo_f h2pi_pos.le
    have hhi_m : (θ / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) < ((k : ℝ) + 1) * (2 * Real.pi) :=
      mul_lt_mul_of_pos_right hhi_f h2pi_pos
    have hsimp : (θ / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) = θ + Real.pi := by
      rw [add_mul, div_mul_cancel₀ θ h2pi_pos.ne']
      ring
    rw [hsimp] at hlo_m hhi_m
    have hlo : -Real.pi ≤ r := by dsimp only [r]; linarith
    have hhi : r < Real.pi := by dsimp only [r]; linarith
    have hrexp : Complex.exp ((r : ℂ) * Complex.I) = 1 := by
      have hr_eq : r = θ + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp only [r]
        rw [Int.cast_neg]
        ring
      rw [hr_eq, Complex.ofReal_add, add_mul, Complex.exp_add, h, exp_int_two_pi_mul_I (-k),
        one_mul]
    have hcos : Real.cos r = 1 := by
      have hre := congrArg Complex.re hrexp
      rw [exp_real_mul_I_re, Complex.one_re] at hre
      exact hre
    have hr0 : r = 0 :=
      (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).mp hcos
    exact ⟨k, by dsimp only [r] at hr0; linarith⟩
  · rintro ⟨k, rfl⟩
    exact exp_int_two_pi_mul_I k

private lemma exp_real_mul_I_eq_exp_iff (a b : ℝ) :
    Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I) ↔
      ∃ k : ℤ, a - b = (k : ℝ) * (2 * Real.pi) := by
  rw [← exp_real_mul_I_eq_one_iff (a - b)]
  constructor
  · intro h
    have hmul :
        Complex.exp ((a : ℂ) * Complex.I) * Complex.exp (((-b : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((b : ℂ) * Complex.I) * Complex.exp (((-b : ℝ) : ℂ) * Complex.I) := by
      rw [h]
    rw [← Complex.exp_add, ← Complex.exp_add] at hmul
    have hL : (a : ℂ) * Complex.I + ((-b : ℝ) : ℂ) * Complex.I = ((a - b : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ofReal_sub, Complex.ofReal_neg]
      ring
    have hR : (b : ℂ) * Complex.I + ((-b : ℝ) : ℂ) * Complex.I = 0 := by
      rw [Complex.ofReal_neg]
      ring
    rwa [hL, hR, Complex.exp_zero] at hmul
  · intro h
    have hmul :
        Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) * Complex.exp ((b : ℂ) * Complex.I) =
          1 * Complex.exp ((b : ℂ) * Complex.I) := by
      rw [h]
    rw [← Complex.exp_add, one_mul] at hmul
    have hL : ((a - b : ℝ) : ℂ) * Complex.I + (b : ℂ) * Complex.I = (a : ℂ) * Complex.I := by
      rw [Complex.ofReal_sub]
      ring
    rwa [hL] at hmul

private lemma exp_real_mul_I_ne_zero (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have h1 := norm_exp_real_mul_I θ
  rw [h, norm_zero] at h1
  norm_num at h1

private lemma complex_re_le_norm (z : ℂ) : z.re ≤ ‖z‖ := by
  by_cases h : 0 ≤ z.re
  · rw [Complex.norm_def]
    exact (Real.le_sqrt h (Complex.normSq_nonneg z)).mpr (by
      rw [Complex.normSq_apply]
      nlinarith [sq_nonneg z.im])
  · linarith [Complex.norm_nonneg z]

private lemma complex_norm_sum_le {α : Type*} (s : Finset α) (f : α → ℂ) :
    ‖∑ x ∈ s, f x‖ ≤ ∑ x ∈ s, ‖f x‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, norm_zero, le_rfl]
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (norm_add_le (f a) (∑ x ∈ t, f x)) (add_le_add_left ih ‖f a‖)

private lemma complex_norm_exp_sub_one (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  rw [Complex.norm_def, Complex.normSq_apply]
  have hre : (Complex.exp ((θ : ℂ) * Complex.I) - 1).re = Real.cos θ - 1 := by
    rw [Complex.sub_re, exp_real_mul_I_re, Complex.one_re]
  have him : (Complex.exp ((θ : ℂ) * Complex.I) - 1).im = Real.sin θ := by
    rw [Complex.sub_im, exp_real_mul_I_im, Complex.one_im, sub_zero]
  rw [hre, him]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have hadd : Real.cos θ = Real.cos (θ / 2 + θ / 2) := by
      congr 1; ring
    rw [hadd, Real.cos_add]
    have hsq := Real.sin_sq_add_cos_sq (θ / 2)
    nlinarith
  have hval : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
      (2 * |Real.sin (θ / 2)|) ^ 2 := by
    have hsq := Real.sin_sq_add_cos_sq θ
    rw [mul_pow, sq_abs]
    nlinarith
  rw [hval, Real.sqrt_sq (by positivity)]

private lemma complex_norm_one_sub_exp_neg (θ : ℝ) :
    ‖1 - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)‖ = 2 * |Real.sin (θ / 2)| := by
  have heq : 1 - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
      -(Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) - 1) := by ring
  rw [heq, norm_neg, complex_norm_exp_sub_one (-θ)]
  have hneg : (-θ) / 2 = -(θ / 2) := by ring
  rw [hneg, Real.sin_neg, abs_neg]

private lemma complex_norm_exp_sub_exp_neg (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)‖ =
      2 * |Real.sin θ| := by
  rw [Complex.norm_def, Complex.normSq_apply]
  have hre :
      (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)).re = 0 := by
    rw [Complex.sub_re, exp_real_mul_I_re, exp_real_mul_I_re, Real.cos_neg, sub_self]
  have him :
      (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)).im =
        2 * Real.sin θ := by
    rw [Complex.sub_im, exp_real_mul_I_im, exp_real_mul_I_im, Real.sin_neg]
    ring
  rw [hre, him]
  have hval : (0 : ℝ) * 0 + (2 * Real.sin θ) * (2 * Real.sin θ) = (2 * |Real.sin θ|) ^ 2 := by
    rw [mul_pow, sq_abs]
    ring
  rw [hval, Real.sqrt_sq (by positivity)]

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0)
    (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hf' : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hcont : ContinuousOn f (Set.Icc 0 x) := fun y _ =>
    (hderiv y).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc 0 x)) := fun y _ =>
    (hderiv y).differentiableAt.differentiableWithinAt
  have hnn : ∀ y ∈ interior (Set.Icc 0 x), 0 ≤ deriv f y := by
    intro y hy
    rw [(hderiv y).deriv]
    exact hf' y (interior_subset hy).1
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont hdiff hnn
  have hle := hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  rwa [hf0] at hle

private lemma cos_le_one_elem (x : ℝ) : Real.cos x ≤ 1 := by
  have hsq := Real.sin_sq_add_cos_sq x
  nlinarith [sq_nonneg (Real.sin x)]

private lemma sin_le_self_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => t - Real.sin t)
    (f' := fun t => 1 - Real.cos t)
    (by norm_num [Real.sin_zero])
    (fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
    (fun t _ => by linarith [cos_le_one_elem t])
    hx
  linarith

private lemma abs_sin_le_abs (x : ℝ) : |Real.sin x| ≤ |x| := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx, abs_le]
    refine ⟨?_, sin_le_self_nonneg hx⟩
    have h := sin_le_self_nonneg hx
    have hneg : -x ≤ Real.sin x := by
      have h0 := nonneg_of_hasDerivAt_nonneg
        (f := fun t => t + Real.sin t)
        (f' := fun t => 1 + Real.cos t)
        (by norm_num [Real.sin_zero])
        (fun t => (hasDerivAt_id t).add (Real.hasDerivAt_sin t))
        (fun t _ => by
          have hsq := Real.sin_sq_add_cos_sq t
          nlinarith [sq_nonneg (Real.sin t)])
        hx
      linarith
    exact hneg
  · have hx' : 0 ≤ -x := by linarith
    have hpos : |Real.sin (-x)| ≤ |-x| := by
      rw [abs_of_nonneg hx', abs_le]
      refine ⟨?_, sin_le_self_nonneg hx'⟩
      have h0 := nonneg_of_hasDerivAt_nonneg
        (f := fun t => t + Real.sin t)
        (f' := fun t => 1 + Real.cos t)
        (by norm_num [Real.sin_zero])
        (fun t => (hasDerivAt_id t).add (Real.hasDerivAt_sin t))
        (fun t _ => by
          have hsq := Real.sin_sq_add_cos_sq t
          nlinarith [sq_nonneg (Real.sin t)])
        hx'
      linarith
    rwa [Real.sin_neg, abs_neg, abs_neg] at hpos

private lemma cos_ge_taylor2 (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hnn : ∀ y : ℝ, 0 ≤ y → 1 - y ^ 2 / 2 ≤ Real.cos y := by
    intro y hy
    have h := nonneg_of_hasDerivAt_nonneg
      (f := fun t => Real.cos t - (1 - t ^ 2 / 2))
      (f' := fun t => t - Real.sin t)
      (by norm_num [Real.cos_zero])
      (fun t => by
        have hd := (Real.hasDerivAt_cos t).sub
          ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)))
        have hf_eq : (fun u : ℝ => Real.cos u - (1 - 1 / 2 * u ^ 2)) =
            (fun u : ℝ => Real.cos u - (1 - u ^ 2 / 2)) := by
          funext u; ring
        have hd_eq : -Real.sin t - (0 - 1 / 2 * (↑(2 : ℕ) * t ^ (2 - 1))) = t - Real.sin t := by
          norm_num; ring
        rw [hf_eq, hd_eq] at hd
        exact hd)
      (fun t ht => by linarith [sin_le_self_nonneg ht])
      hy
    linarith
  by_cases hx : 0 ≤ x
  · exact hnn x hx
  · have h := hnn (-x) (by linarith)
    rw [Real.cos_neg] at h
    linarith [show (-x) ^ 2 = x ^ 2 by ring]

private lemma sin_ge_taylor3 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (by norm_num [Real.sin_zero])
    (fun t => by
      have hd := (Real.hasDerivAt_sin t).sub
        ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ)))
      have hf_eq : (fun u : ℝ => Real.sin u - (u - 1 / 6 * u ^ 3)) =
          (fun u : ℝ => Real.sin u - (u - u ^ 3 / 6)) := by
        funext u; ring
      have hd_eq : Real.cos t - (1 - 1 / 6 * (↑(3 : ℕ) * t ^ (3 - 1))) =
          Real.cos t - (1 - t ^ 2 / 2) := by
        norm_num; ring
      rw [hf_eq, hd_eq] at hd
      exact hd)
    (fun t _ => by linarith [cos_ge_taylor2 t])
    hx
  linarith

private lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6))
    (by norm_num [Real.cos_zero])
    (fun t => by
      have hd := (((hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))).add
        ((hasDerivAt_pow 4 t).const_mul (1 / 24 : ℝ))).sub (Real.hasDerivAt_cos t)
      have hf_eq : (fun u : ℝ => (1 - 1 / 2 * u ^ 2 + 1 / 24 * u ^ 4) - Real.cos u) =
          (fun u : ℝ => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u) := by
        funext u; ring
      have hd_eq : (0 - 1 / 2 * (↑(2 : ℕ) * t ^ (2 - 1)) + 1 / 24 * (↑(4 : ℕ) * t ^ (4 - 1))) -
          (-Real.sin t) = Real.sin t - (t - t ^ 3 / 6) := by
        norm_num; ring
      rw [hf_eq, hd_eq] at hd
      exact hd)
    (fun t ht => by linarith [sin_ge_taylor3 ht])
    hx
  linarith

private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (by norm_num [Real.sin_zero])
    (fun t => by
      have hd := (((hasDerivAt_id t).sub
        ((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ))).add
        ((hasDerivAt_pow 5 t).const_mul (1 / 120 : ℝ))).sub (Real.hasDerivAt_sin t)
      have hf_eq : (fun u : ℝ => (u - 1 / 6 * u ^ 3 + 1 / 120 * u ^ 5) - Real.sin u) =
          (fun u : ℝ => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u) := by
        funext u; ring
      have hd_eq : (1 - 1 / 6 * (↑(3 : ℕ) * t ^ (3 - 1)) + 1 / 120 * (↑(5 : ℕ) * t ^ (5 - 1))) -
          Real.cos t = (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := by
        norm_num; ring
      rw [hf_eq, hd_eq] at hd
      exact hd)
    (fun t ht => by linarith [cos_le_taylor4 ht])
    hx
  linarith

private lemma cos_ge_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (by norm_num [Real.cos_zero])
    (fun t => by
      have hd := (Real.hasDerivAt_cos t).sub
        ((((hasDerivAt_const t (1 : ℝ)).sub
          ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))).add
          ((hasDerivAt_pow 4 t).const_mul (1 / 24 : ℝ))).sub
          ((hasDerivAt_pow 6 t).const_mul (1 / 720 : ℝ)))
      have hf_eq : (fun u : ℝ => Real.cos u - (1 - 1 / 2 * u ^ 2 + 1 / 24 * u ^ 4 - 1 / 720 * u ^ 6)) =
          (fun u : ℝ => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)) := by
        funext u; ring
      have hd_eq : -Real.sin t -
          (0 - 1 / 2 * (↑(2 : ℕ) * t ^ (2 - 1)) + 1 / 24 * (↑(4 : ℕ) * t ^ (4 - 1)) -
            1 / 720 * (↑(6 : ℕ) * t ^ (6 - 1))) =
          (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := by
        norm_num; ring
      rw [hf_eq, hd_eq] at hd
      exact hd)
    (fun t ht => by linarith [sin_le_taylor5 ht])
    hx
  linarith

private lemma sin_ge_taylor7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (by norm_num [Real.sin_zero])
    (fun t => by
      have hd := (Real.hasDerivAt_sin t).sub
        ((((hasDerivAt_id t).sub
          ((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ))).add
          ((hasDerivAt_pow 5 t).const_mul (1 / 120 : ℝ))).sub
          ((hasDerivAt_pow 7 t).const_mul (1 / 5040 : ℝ)))
      have hf_eq : (fun u : ℝ => Real.sin u - (u - 1 / 6 * u ^ 3 + 1 / 120 * u ^ 5 - 1 / 5040 * u ^ 7)) =
          (fun u : ℝ => Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)) := by
        funext u; ring
      have hd_eq : Real.cos t -
          (1 - 1 / 6 * (↑(3 : ℕ) * t ^ (3 - 1)) + 1 / 120 * (↑(5 : ℕ) * t ^ (5 - 1)) -
            1 / 5040 * (↑(7 : ℕ) * t ^ (7 - 1))) =
          Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) := by
        norm_num; ring
      rw [hf_eq, hd_eq] at hd
      exact hd)
    (fun t ht => by linarith [cos_ge_taylor6 ht])
    hx
  linarith

private lemma cos_le_taylor8 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (by norm_num [Real.cos_zero])
    (fun t => by
      have hd := (((((hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))).add
        ((hasDerivAt_pow 4 t).const_mul (1 / 24 : ℝ))).sub
        ((hasDerivAt_pow 6 t).const_mul (1 / 720 : ℝ))).add
        ((hasDerivAt_pow 8 t).const_mul (1 / 40320 : ℝ))).sub (Real.hasDerivAt_cos t)
      have hf_eq :
          (fun u : ℝ =>
            (1 - 1 / 2 * u ^ 2 + 1 / 24 * u ^ 4 - 1 / 720 * u ^ 6 + 1 / 40320 * u ^ 8) -
              Real.cos u) =
          (fun u : ℝ =>
            (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320) - Real.cos u) := by
        funext u; ring
      have hd_eq :
          (0 - 1 / 2 * (↑(2 : ℕ) * t ^ (2 - 1)) + 1 / 24 * (↑(4 : ℕ) * t ^ (4 - 1)) -
            1 / 720 * (↑(6 : ℕ) * t ^ (6 - 1)) + 1 / 40320 * (↑(8 : ℕ) * t ^ (8 - 1))) -
            (-Real.sin t) =
          Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) := by
        norm_num; ring
      rw [hf_eq, hd_eq] at hd
      exact hd)
    (fun t ht => by linarith [sin_ge_taylor7 ht])
    hx
  linarith

private lemma sin_le_taylor9 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
    (by norm_num [Real.sin_zero])
    (fun t => by
      have hd := (((((hasDerivAt_id t).sub
        ((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ))).add
        ((hasDerivAt_pow 5 t).const_mul (1 / 120 : ℝ))).sub
        ((hasDerivAt_pow 7 t).const_mul (1 / 5040 : ℝ))).add
        ((hasDerivAt_pow 9 t).const_mul (1 / 362880 : ℝ))).sub (Real.hasDerivAt_sin t)
      have hf_eq :
          (fun u : ℝ =>
            (u - 1 / 6 * u ^ 3 + 1 / 120 * u ^ 5 - 1 / 5040 * u ^ 7 + 1 / 362880 * u ^ 9) -
              Real.sin u) =
          (fun u : ℝ =>
            (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880) - Real.sin u) := by
        funext u; ring
      have hd_eq :
          (1 - 1 / 6 * (↑(3 : ℕ) * t ^ (3 - 1)) + 1 / 120 * (↑(5 : ℕ) * t ^ (5 - 1)) -
            1 / 5040 * (↑(7 : ℕ) * t ^ (7 - 1)) + 1 / 362880 * (↑(9 : ℕ) * t ^ (9 - 1))) -
            Real.cos t =
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t := by
        norm_num; ring
      rw [hf_eq, hd_eq] at hd
      exact hd)
    (fun t ht => by linarith [cos_le_taylor8 ht])
    hx
  linarith

private lemma cos_antitone_Icc_pi {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    Real.cos b ≤ Real.cos a := by
  have hcont : ContinuousOn (fun x : ℝ => -Real.cos x) (Set.Icc a b) := fun y _ =>
    (Real.hasDerivAt_cos y).neg.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun x : ℝ => -Real.cos x) (interior (Set.Icc a b)) := fun y _ =>
    (Real.hasDerivAt_cos y).neg.differentiableAt.differentiableWithinAt
  have hnn : ∀ y ∈ interior (Set.Icc a b), 0 ≤ deriv (fun x : ℝ => -Real.cos x) y := by
    intro y hy
    rw [interior_Icc] at hy
    rw [(Real.hasDerivAt_cos y).neg.deriv, neg_neg]
    exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_lt ha hy.1) (lt_of_lt_of_le hy.2 hb)).le
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff hnn
  have hle := hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  linarith

private lemma sin_monotone_Icc_pi_div_two {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ Real.pi / 2) : Real.sin a ≤ Real.sin b := by
  have hcont : ContinuousOn Real.sin (Set.Icc a b) := fun y _ =>
    (Real.hasDerivAt_sin y).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ Real.sin (interior (Set.Icc a b)) := fun y _ =>
    (Real.hasDerivAt_sin y).differentiableAt.differentiableWithinAt
  have hnn : ∀ y ∈ interior (Set.Icc a b), 0 ≤ deriv Real.sin y := by
    intro y hy
    rw [interior_Icc] at hy
    rw [(Real.hasDerivAt_sin y).deriv]
    have hrew : Real.cos y = Real.sin (Real.pi / 2 - y) := by
      rw [Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]
      ring
    rw [hrew]
    have hpos1 : 0 < Real.pi / 2 - y := by linarith [hy.2, hb]
    have hlt : Real.pi / 2 - y < Real.pi := by linarith [hy.1, ha, Real.pi_pos]
    exact (Real.sin_pos_of_pos_of_lt_pi hpos1 hlt).le
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff hnn
  exact hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

private lemma pi_bounds_d4 : (3.1415 : ℝ) < Real.pi ∧ Real.pi < (3.1416 : ℝ) := by
  have h2_le : (2 : ℝ) ≤ Real.pi := by
    by_contra hlt
    have hpi2 : Real.pi / 2 < 1 := by linarith
    have hc := cos_ge_taylor2 (Real.pi / 2)
    rw [Real.cos_pi_div_two] at hc
    have hsq : (Real.pi / 2) ^ 2 < 1 := by
      have hp0 : 0 < Real.pi / 2 := by linarith [Real.pi_pos]
      nlinarith
    linarith
  have hcos_two : ∀ y : ℝ, Real.cos (2 * y) = 1 - 2 * Real.sin y ^ 2 := by
    intro y
    have hadd : Real.cos (2 * y) = Real.cos (y + y) := by congr 1; ring
    rw [hadd, Real.cos_add]
    have hsq := Real.sin_sq_add_cos_sq y
    nlinarith
  have hlo : (3.1415 : ℝ) < Real.pi := by
    let y : ℝ := 3.1415 / 4
    have hy0 : 0 ≤ y := by dsimp only [y]; norm_num
    have hsy_pos : 0 < Real.sin y :=
      Real.sin_pos_of_pos_of_lt_pi (by dsimp only [y]; norm_num)
        (by dsimp only [y]; linarith)
    have hsy_le : Real.sin y ≤ y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880 :=
      sin_le_taylor9 hy0
    have hbound : (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880) ^ 2 < 1 / 2 := by
      dsimp only [y]; norm_num
    have hcos_pos : 0 < Real.cos (2 * y) := by
      rw [hcos_two]
      nlinarith
    by_contra hle
    have hanti := cos_antitone_Icc_pi (by linarith [Real.pi_pos])
      (show Real.pi / 2 ≤ 2 * y by dsimp only [y]; linarith)
      (by dsimp only [y]; linarith)
    rw [Real.cos_pi_div_two] at hanti
    linarith
  have hhi : Real.pi < (3.1416 : ℝ) := by
    let y : ℝ := 3.1416 / 4
    have hy0 : 0 ≤ y := by dsimp only [y]; norm_num
    have hsy_ge : y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 ≤ Real.sin y :=
      sin_ge_taylor7 hy0
    have hlhs_pos : 0 < y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 := by
      dsimp only [y]; norm_num
    have hbound : (1 / 2 : ℝ) < (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040) ^ 2 := by
      dsimp only [y]; norm_num
    have hcos_neg : Real.cos (2 * y) < 0 := by
      rw [hcos_two]
      nlinarith
    by_contra hge
    have hanti := cos_antitone_Icc_pi (by dsimp only [y]; norm_num)
      (show 2 * y ≤ Real.pi / 2 by dsimp only [y]; linarith)
      (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_two] at hanti
    linarith
  exact ⟨hlo, hhi⟩

/-! ## Section 1: Two-Half Complex Aliasing & Zero-Slip Wrapping Margin -/

/-- Intra-burst half-window phase `θ_{ij}(φ, g; Δτ) = (φ j - φ i) + g * (τ j - τ i) + g * Δτ`. -/
def halfWindowPhase {n : ℕ} (tau phi : Fin n → ℝ) (g Δτ : ℝ) (i j : Fin n) : ℝ :=
  (phi j - phi i) + g * (tau j - tau i) + g * Δτ

/-- Complex unit-modulus half-window observation `exp(i * θ_{ij}(φ, g; Δτ))`. -/
noncomputable def halfWindowUnit {n : ℕ} (tau phi : Fin n → ℝ) (g Δτ : ℝ) (i j : Fin n) : ℂ :=
  Complex.exp (((halfWindowPhase tau phi g Δτ i j : ℝ) : ℂ) * Complex.I)

/-- Principal-branch angle wrapper mapping `ℝ → [-π, π)`. -/
noncomputable def wrapAngle (x : ℝ) : ℝ :=
  x - (Int.floor (x / (2 * Real.pi) + 1 / 2) : ℝ) * (2 * Real.pi)

/-- **Theorem 1 (`two_half_complex_alias_iff`)**:
Closes the real-vs-complex gap of `Stage22_CFO_NonDeg.intraburst_two_half_breaks_gauge`:
1. For any `Δτ ≠ 0`, two complex half-window cross-products agree iff
   `∃ k : ℤ, g' = g + k * π / Δτ` (exact complex alias lattice);
2. Under the pairwise unwrapped hypothesis `|g' - g| < π / |Δτ|` (guaranteed by
   `|g| < π / (2 * |Δτ|)` and `|g'| < π / (2 * |Δτ|)`), equality forces `g' = g`;
3. For Stage 20C (`W = 512, Δτ = 128`), `exp(i * 128 * (ω + 2π / 128)) = exp(i * 128 * ω)`,
   `exp(i * 2 * (ω + π / 128) * 128) = exp(i * 2 * ω * 128)`, and `π / 256 < π / 128 < 0.05`. -/
theorem two_half_complex_alias_iff :
    (∀ {n : ℕ} (tau phi : Fin n → ℝ) (g g' Δτ : ℝ) (i j : Fin n),
      Δτ ≠ 0 →
      (starRingEnd ℂ (halfWindowUnit tau phi g' (-Δτ) i j) * halfWindowUnit tau phi g' Δτ i j =
        starRingEnd ℂ (halfWindowUnit tau phi g (-Δτ) i j) * halfWindowUnit tau phi g Δτ i j ↔
        ∃ k : ℤ, g' = g + (k : ℝ) * Real.pi / Δτ)) ∧
    (∀ {n : ℕ} (tau phi : Fin n → ℝ) (g g' Δτ : ℝ) (i j : Fin n),
      Δτ ≠ 0 →
      |g' - g| < Real.pi / |Δτ| →
      starRingEnd ℂ (halfWindowUnit tau phi g' (-Δτ) i j) * halfWindowUnit tau phi g' Δτ i j =
        starRingEnd ℂ (halfWindowUnit tau phi g (-Δτ) i j) * halfWindowUnit tau phi g Δτ i j →
      g' = g) ∧
    (∀ ω : ℝ,
      Complex.exp (((128 * (ω + 2 * Real.pi / 128) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((128 * ω : ℝ) : ℂ) * Complex.I) ∧
      Complex.exp (((2 * (ω + Real.pi / 128) * 128 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * ω * 128 : ℝ) : ℂ) * Complex.I)) ∧
    (Real.pi / 256 < Real.pi / 128 ∧ Real.pi / 128 < (0.05 : ℝ)) := by
  have hcross : ∀ {n : ℕ} (tau phi : Fin n → ℝ) (g Δτ : ℝ) (i j : Fin n),
      starRingEnd ℂ (halfWindowUnit tau phi g (-Δτ) i j) * halfWindowUnit tau phi g Δτ i j =
        Complex.exp (((2 * g * Δτ : ℝ) : ℂ) * Complex.I) := by
    intro _ tau phi g Δτ i j
    unfold halfWindowUnit
    rw [conj_exp_mul_I, ← Complex.exp_add]
    congr 1
    have hsum : -halfWindowPhase tau phi g (-Δτ) i j + halfWindowPhase tau phi g Δτ i j =
        2 * g * Δτ := by
      unfold halfWindowPhase
      ring
    rw [← add_mul, ← Complex.ofReal_add, hsum]
  have hiff : ∀ {n : ℕ} (tau phi : Fin n → ℝ) (g g' Δτ : ℝ) (i j : Fin n),
      Δτ ≠ 0 →
      (starRingEnd ℂ (halfWindowUnit tau phi g' (-Δτ) i j) * halfWindowUnit tau phi g' Δτ i j =
        starRingEnd ℂ (halfWindowUnit tau phi g (-Δτ) i j) * halfWindowUnit tau phi g Δτ i j ↔
        ∃ k : ℤ, g' = g + (k : ℝ) * Real.pi / Δτ) := by
    intro _ tau phi g g' Δτ i j hΔτ
    rw [hcross, hcross, exp_real_mul_I_eq_exp_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      field_simp [hΔτ]
      linarith
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      field_simp [hΔτ]
      ring
  refine ⟨hiff, ?_, ?_, ?_⟩
  · intro _ tau phi g g' Δτ i j hΔτ hbound hEq
    rcases (hiff tau phi g g' Δτ i j hΔτ).mp hEq with ⟨k, rfl⟩
    have hsub : |g + (k : ℝ) * Real.pi / Δτ - g| = |(k : ℝ)| * (Real.pi / |Δτ|) := by
      have h1 : g + (k : ℝ) * Real.pi / Δτ - g = (k : ℝ) * Real.pi / Δτ := by ring
      rw [h1, abs_div, abs_mul, abs_of_pos Real.pi_pos]
      ring
    rw [hsub] at hbound
    have hpos : 0 < Real.pi / |Δτ| := div_pos Real.pi_pos (abs_pos.mpr hΔτ)
    have hk_lt : |(k : ℝ)| < 1 := by
      nlinarith
    have hk0 : k = 0 := by
      have habs : (k.natAbs : ℝ) = |(k : ℝ)| := by
        by_cases hkn : 0 ≤ k
        · have heq : k = (k.natAbs : ℤ) := by omega
          rw [heq, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
        · have heq : k = -((k.natAbs : ℤ)) := by omega
          rw [heq, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      have hlt_n : (k.natAbs : ℝ) < 1 := by linarith
      have hn0 : k.natAbs = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hne)
        linarith
      omega
    subst hk0
    simp only [Int.cast_zero, zero_mul, zero_div, add_zero]
  · intro ω
    constructor
    · have h1 : (128 * (ω + 2 * Real.pi / 128) : ℝ) = 128 * ω + 2 * Real.pi := by ring
      rw [h1, Complex.ofReal_add, add_mul, Complex.exp_add, exp_two_pi_mul_I, mul_one]
    · have h2 : (2 * (ω + Real.pi / 128) * 128 : ℝ) = 2 * ω * 128 + 2 * Real.pi := by ring
      rw [h2, Complex.ofReal_add, add_mul, Complex.exp_add, exp_two_pi_mul_I, mul_one]
  · rcases pi_bounds_d4 with ⟨_, hhi⟩
    exact ⟨by linarith [Real.pi_pos], by linarith⟩

/-- **Theorem 1b (`wrapped_phase_zero_slip_margin`)**:
For any admission cutoff `0 < ν_admit < π / (2 * Δτ)` with `0 < Δτ`, whenever `|g| ≤ ν_admit`
and `|ε| < π - 2 * Δτ * ν_admit`, principal-branch wrapping incurs zero wrap slips:
`wrapAngle (2 * g * Δτ + ε) = 2 * g * Δτ + ε`. At Stage 22B `g = 4, W = 512, Δτ = 128`
(`ν_admit = 4 / 512`), the separation margin is `π - 2 > 1.1415 rad`. -/
theorem wrapped_phase_zero_slip_margin :
    (∀ x : ℝ, -Real.pi ≤ wrapAngle x ∧ wrapAngle x < Real.pi ∧
      Complex.exp ((wrapAngle x : ℂ) * Complex.I) = Complex.exp ((x : ℂ) * Complex.I)) ∧
    (∀ x : ℝ, -Real.pi ≤ x → x < Real.pi → wrapAngle x = x) ∧
    (∀ ν_admit g Δτ ε : ℝ,
      0 < Δτ → 0 < ν_admit → ν_admit < Real.pi / (2 * Δτ) →
      |g| ≤ ν_admit → |ε| < Real.pi - 2 * Δτ * ν_admit →
      wrapAngle (2 * g * Δτ + ε) = 2 * g * Δτ + ε) ∧
    (Real.pi - 2 * 128 * ((4 : ℝ) / 512) = Real.pi - 2 ∧
      (1.1415 : ℝ) < Real.pi - 2) := by
  have hrange : ∀ x : ℝ, -Real.pi ≤ wrapAngle x ∧ wrapAngle x < Real.pi := by
    intro x
    have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
    let k : ℤ := Int.floor (x / (2 * Real.pi) + 1 / 2)
    have hlo_m : (k : ℝ) * (2 * Real.pi) ≤ (x / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right (Int.floor_le _) h2pi_pos.le
    have hhi_m : (x / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) < ((k : ℝ) + 1) * (2 * Real.pi) :=
      mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) h2pi_pos
    have hsimp : (x / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) = x + Real.pi := by
      rw [add_mul, div_mul_cancel₀ x h2pi_pos.ne']
      ring
    rw [hsimp] at hlo_m hhi_m
    unfold wrapAngle
    exact ⟨by linarith, by linarith⟩
  have hid : ∀ x : ℝ, -Real.pi ≤ x → x < Real.pi → wrapAngle x = x := by
    intro x hlo hhi
    have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
    have hfl : Int.floor (x / (2 * Real.pi) + 1 / 2) = 0 := by
      have h0 : (0 : ℝ) ≤ x / (2 * Real.pi) + 1 / 2 := by
        have h1 : (-Real.pi) / (2 * Real.pi) ≤ x / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hlo h2pi_pos.le
        have h2 : (-Real.pi) / (2 * Real.pi) = -(1 / 2 : ℝ) := by
          field_simp [Real.pi_pos.ne']
        linarith
      have h1 : x / (2 * Real.pi) + 1 / 2 < 1 := by
        have h1' : x / (2 * Real.pi) < Real.pi / (2 * Real.pi) :=
          div_lt_div_of_pos_right hhi h2pi_pos
        have h2' : Real.pi / (2 * Real.pi) = (1 / 2 : ℝ) := by
          field_simp [Real.pi_pos.ne']
        linarith
      have hle := Int.floor_le (x / (2 * Real.pi) + 1 / 2)
      have hlt := Int.lt_floor_add_one (x / (2 * Real.pi) + 1 / 2)
      have hz1 : (0 : ℝ) < (Int.floor (x / (2 * Real.pi) + 1 / 2) : ℝ) + 1 := by linarith
      have hz2 : (Int.floor (x / (2 * Real.pi) + 1 / 2) : ℝ) < 1 := by linarith
      have hz1i : (0 : ℤ) < Int.floor (x / (2 * Real.pi) + 1 / 2) + 1 := by exact_mod_cast hz1
      have hz2i : Int.floor (x / (2 * Real.pi) + 1 / 2) < 1 := by exact_mod_cast hz2
      omega
    unfold wrapAngle
    rw [hfl, Int.cast_zero, zero_mul, sub_zero]
  refine ⟨?_, hid, ?_, ?_⟩
  · intro x
    refine ⟨(hrange x).1, (hrange x).2, ?_⟩
    rw [exp_real_mul_I_eq_exp_iff]
    refine ⟨-Int.floor (x / (2 * Real.pi) + 1 / 2), ?_⟩
    unfold wrapAngle
    rw [Int.cast_neg]
    ring
  · intro ν_admit g Δτ ε hΔτ _ _ hg hε
    have habs_g : |2 * g * Δτ| ≤ 2 * Δτ * ν_admit := by
      have h1 : |2 * g * Δτ| = 2 * Δτ * |g| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hΔτ]
        ring
      rw [h1]
      nlinarith
    have hlt_pi : |2 * g * Δτ + ε| < Real.pi := by
      have hg_bd := abs_le.mp habs_g
      have hε_bd := abs_lt.mp hε
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [abs_lt] at hlt_pi
    exact hid _ hlt_pi.1.le hlt_pi.2
  · rcases pi_bounds_d4 with ⟨hlo, _⟩
    exact ⟨by norm_num, by linarith⟩

/-! ## Section 2: Full-Burst `MF` Global Identifiability & `8W`-FFT Branch Margin -/

/-- Centered sample timestamp `τ[t] = t - H + 1/2` for an even window `W = 2 * H`. -/
def centeredTau (H : ℕ) (t : Fin (2 * H)) : ℝ :=
  (t.val : ℝ) - (H : ℝ) + 1 / 2

/-- Full-burst `MF` cross-correlation observation with flat-fading non-vanishing pilot `p`,
differential phase `Δφ`, differential CFO `ν`, and half-window sign `q ∈ {+1, -1}`. -/
noncomputable def fullBurstObs (H : ℕ) (p : Fin (2 * H) → ℂ) (Δφ ν : ℝ) (q : ℤ)
    (t : Fin (2 * H)) : ℂ :=
  p t * Complex.exp (((Δφ + ν * centeredTau H t : ℝ) : ℂ) * Complex.I) *
    (if t.val < H then (1 : ℂ) else (q : ℂ))

/-- **Theorem 2 (`full_burst_mf_global_identifiability`)**:
1. Under explicit flat-fading non-vanishing pilot `∀ t, p t ≠ 0`, matching complex exponentials
   across consecutive lags `t, t + 1` uniquely identifies `exp(i * ω)` globally on `S¹` and
   uniquely determines `ω ∈ (-π, π]`;
2. For any even window `W = 2 * H ≥ 4` and any `∀ t, p t ≠ 0`, matching `fullBurstObs` across
   all `t : Fin (2 * H)` uniquely identifies `(ν, q, Δφ) ∈ [-π, π) × {+1, -1} × [-π, π)`. -/
theorem full_burst_mf_global_identifiability :
    (∀ (L : ℕ) (p : Fin (L + 1) → ℂ) (φ φ' ω ω' : ℝ) (t : Fin L),
      p t.castSucc ≠ 0 → p t.succ ≠ 0 →
      p t.castSucc * Complex.exp (((φ' + ω' * (t.val : ℝ) : ℝ) : ℂ) * Complex.I) =
        p t.castSucc * Complex.exp (((φ + ω * (t.val : ℝ) : ℝ) : ℂ) * Complex.I) →
      p t.succ * Complex.exp (((φ' + ω' * ((t.val + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
        p t.succ * Complex.exp (((φ + ω * ((t.val + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) →
      Complex.exp ((ω' : ℂ) * Complex.I) = Complex.exp ((ω : ℂ) * Complex.I) ∧
      (-Real.pi < ω ∧ ω ≤ Real.pi → -Real.pi < ω' ∧ ω' ≤ Real.pi → ω' = ω)) ∧
    (∀ (H : ℕ) (_ : 2 ≤ H) (p : Fin (2 * H) → ℂ)
      (Δφ Δφ' ν ν' : ℝ) (q q' : ℤ),
      (∀ t : Fin (2 * H), p t ≠ 0) →
      (q = 1 ∨ q = -1) → (q' = 1 ∨ q' = -1) →
      (-Real.pi ≤ ν ∧ ν < Real.pi) → (-Real.pi ≤ ν' ∧ ν' < Real.pi) →
      (-Real.pi ≤ Δφ ∧ Δφ < Real.pi) → (-Real.pi ≤ Δφ' ∧ Δφ' < Real.pi) →
      (∀ t : Fin (2 * H), fullBurstObs H p Δφ' ν' q' t = fullBurstObs H p Δφ ν q t) →
      ν' = ν ∧ q' = q ∧ Δφ' = Δφ) := by
  constructor
  · intro L p φ φ' ω ω' t hp0 hp1 h0 h1
    have h0' : Complex.exp (((φ' + ω' * (t.val : ℝ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((φ + ω * (t.val : ℝ) : ℝ) : ℂ) * Complex.I) :=
      mul_left_cancel₀ hp0 h0
    have h1' : Complex.exp (((φ' + ω' * ((t.val + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((φ + ω * ((t.val + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) :=
      mul_left_cancel₀ hp1 h1
    have hstep : ∀ (a b : ℝ),
        Complex.exp (((a + b * ((t.val + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((a + b * (t.val : ℝ) : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((b : ℂ) * Complex.I) := by
      intro a b
      rw [← Complex.exp_add]
      congr 1
      have harg : a + b * ((t.val + 1 : ℕ) : ℝ) = (a + b * (t.val : ℝ)) + b := by
        rw [Nat.cast_add, Nat.cast_one]; ring
      rw [harg, Complex.ofReal_add, add_mul]
    rw [hstep φ' ω', hstep φ ω, h0'] at h1'
    have hexp : Complex.exp ((ω' : ℂ) * Complex.I) = Complex.exp ((ω : ℂ) * Complex.I) :=
      mul_left_cancel₀ (exp_real_mul_I_ne_zero _) h1'
    refine ⟨hexp, ?_⟩
    intro hω hω'
    rcases (exp_real_mul_I_eq_exp_iff ω' ω).mp hexp with ⟨k, hk⟩
    have h2pi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
    have hlt1 : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith [hω.1, hω.2, hω'.1, hω'.2]
    have hlt2 : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [hω.1, hω.2, hω'.1, hω'.2]
    have hk1 : (-1 : ℝ) < (k : ℝ) := by nlinarith
    have hk2 : (k : ℝ) < (1 : ℝ) := by nlinarith
    have hk1i : (-1 : ℤ) < k := by exact_mod_cast hk1
    have hk2i : k < (1 : ℤ) := by exact_mod_cast hk2
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [Int.cast_zero, zero_mul] at hk
    linarith
  · intro H hH p Δφ Δφ' ν ν' q q' hp _ _ hν hν' hφ hφ' heq
    let t0 : Fin (2 * H) := ⟨0, by omega⟩
    let t1 : Fin (2 * H) := ⟨1, by omega⟩
    let tH : Fin (2 * H) := ⟨H, by omega⟩
    have h0 := heq t0
    have h1 := heq t1
    have hH_eq := heq tH
    have hlt0 : t0.val < H := by dsimp only [t0]; omega
    have hlt1 : t1.val < H := by dsimp only [t1]; omega
    have hnotH : ¬ tH.val < H := by dsimp only [tH]; omega
    unfold fullBurstObs at h0 h1 hH_eq
    rw [if_pos hlt0, if_pos hlt0, mul_one, mul_one] at h0
    rw [if_pos hlt1, if_pos hlt1, mul_one, mul_one] at h1
    rw [if_neg hnotH, if_neg hnotH] at hH_eq
    have he0 : Complex.exp (((Δφ' + ν' * centeredTau H t0 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((Δφ + ν * centeredTau H t0 : ℝ) : ℂ) * Complex.I) :=
      mul_left_cancel₀ (hp t0) h0
    have he1 : Complex.exp (((Δφ' + ν' * centeredTau H t1 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((Δφ + ν * centeredTau H t1 : ℝ) : ℂ) * Complex.I) :=
      mul_left_cancel₀ (hp t1) h1
    have htau_step : ∀ (a b : ℝ),
        Complex.exp (((a + b * centeredTau H t1 : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((a + b * centeredTau H t0 : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((b : ℂ) * Complex.I) := by
      intro a b
      rw [← Complex.exp_add]
      congr 1
      have hd : a + b * centeredTau H t1 = (a + b * centeredTau H t0) + b := by
        unfold centeredTau; dsimp only [t0, t1]; push_cast; ring
      rw [hd, Complex.ofReal_add, add_mul]
    rw [htau_step Δφ' ν', htau_step Δφ ν, he0] at he1
    have hexp_ν : Complex.exp ((ν' : ℂ) * Complex.I) = Complex.exp ((ν : ℂ) * Complex.I) :=
      mul_left_cancel₀ (exp_real_mul_I_ne_zero _) he1
    have hν_eq : ν' = ν := by
      rcases (exp_real_mul_I_eq_exp_iff ν' ν).mp hexp_ν with ⟨k, hk⟩
      have h2pi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
      have h1' : (-1 : ℝ) < (k : ℝ) := by nlinarith [hν.1, hν.2, hν'.1, hν'.2]
      have h2' : (k : ℝ) < (1 : ℝ) := by nlinarith [hν.1, hν.2, hν'.1, hν'.2]
      have hk1i : (-1 : ℤ) < k := by exact_mod_cast h1'
      have hk2i : k < (1 : ℤ) := by exact_mod_cast h2'
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [Int.cast_zero, zero_mul] at hk
      linarith
    subst hν_eq
    have hexp_φ : Complex.exp ((Δφ' : ℂ) * Complex.I) = Complex.exp ((Δφ : ℂ) * Complex.I) := by
      have hf : ∀ a : ℝ,
          Complex.exp (((a + ν' * centeredTau H t0 : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((a : ℂ) * Complex.I) *
              Complex.exp (((ν' * centeredTau H t0 : ℝ) : ℂ) * Complex.I) := by
        intro a; rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
      rw [hf Δφ', hf Δφ] at he0
      exact mul_right_cancel₀ (exp_real_mul_I_ne_zero _) he0
    have hφ_eq : Δφ' = Δφ := by
      rcases (exp_real_mul_I_eq_exp_iff Δφ' Δφ).mp hexp_φ with ⟨k, hk⟩
      have h2pi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
      have h1' : (-1 : ℝ) < (k : ℝ) := by nlinarith [hφ.1, hφ.2, hφ'.1, hφ'.2]
      have h2' : (k : ℝ) < (1 : ℝ) := by nlinarith [hφ.1, hφ.2, hφ'.1, hφ'.2]
      have hk1i : (-1 : ℤ) < k := by exact_mod_cast h1'
      have hk2i : k < (1 : ℤ) := by exact_mod_cast h2'
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [Int.cast_zero, zero_mul] at hk
      linarith
    subst hφ_eq
    have hq_c : (q' : ℂ) = (q : ℂ) := by
      have hcancel := mul_left_cancel₀ (hp tH) hH_eq
      exact mul_left_cancel₀ (exp_real_mul_I_ne_zero _) hcancel
    have hq_eq : q' = q := by
      exact_mod_cast hq_c
    exact ⟨rfl, hq_eq, rfl⟩

/-- Noiseless `MF` correlation sum `S(δ, s) = ∑_t s^{1_{t ≥ H}} exp(-i * δ * τ[t])`. -/
noncomputable def corrSum (H : ℕ) (δ : ℝ) (s : ℤ) : ℂ :=
  ∑ t : Fin (2 * H),
    (if t.val < H then (1 : ℂ) else (s : ℂ)) *
      Complex.exp (((-δ * centeredTau H t : ℝ) : ℂ) * Complex.I)

/-- Real main-branch correlation sum `S₀(δ) = ∑_t cos(δ * τ[t])`. -/
noncomputable def mfS0 (H : ℕ) (δ : ℝ) : ℝ :=
  ∑ t : Fin (2 * H), Real.cos (δ * centeredTau H t)

/-- First derivative factor `S₁(δ) = ∑_t τ[t] * sin(δ * τ[t])` (`S₀' = -S₁`). -/
noncomputable def mfS1 (H : ℕ) (δ : ℝ) : ℝ :=
  ∑ t : Fin (2 * H), centeredTau H t * Real.sin (δ * centeredTau H t)

/-- Second derivative factor `S₂(δ) = -∑_t τ[t]² * cos(δ * τ[t])` (`S₀'' = S₂`). -/
noncomputable def mfS2 (H : ℕ) (δ : ℝ) : ℝ :=
  -∑ t : Fin (2 * H), centeredTau H t ^ 2 * Real.cos (δ * centeredTau H t)

/-- Exact second derivative `J''(δ) = 2 * (S₁(δ)² + S₀(δ) * S₂(δ))` of `J(δ) = S₀(δ)²`. -/
noncomputable def mfJ2 (H : ℕ) (δ : ℝ) : ℝ :=
  2 * (mfS1 H δ ^ 2 + mfS0 H δ * mfS2 H δ)

/-- Elementary `8W`-FFT main-lobe lower-bound constant `c₀ = 1 - (π / 16)² / 6 ≈ 0.993574`. -/
noncomputable def mfC0 : ℝ :=
  1 - (Real.pi / 16) ^ 2 / 6

private lemma centeredTau_rev (H : ℕ) (t : Fin (2 * H)) :
    centeredTau H t.rev = -centeredTau H t := by
  unfold centeredTau
  have hval : t.rev.val = 2 * H - 1 - t.val := by
    rw [Fin.val_rev]
    omega
  rw [hval, Nat.cast_sub (by omega : t.val ≤ 2 * H - 1),
    Nat.cast_sub (by omega : 1 ≤ 2 * H), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

private lemma abs_centeredTau_lt (H : ℕ) (t : Fin (2 * H)) :
    |centeredTau H t| < (H : ℝ) := by
  unfold centeredTau
  rw [abs_lt]
  have hhi : (t.val : ℝ) ≤ (2 * H : ℝ) - 1 := by
    have ht : t.val + 1 ≤ 2 * H := t.isLt
    have hr : (t.val : ℝ) + 1 ≤ (2 * H : ℝ) := by exact_mod_cast ht
    linarith
  have hlo : (0 : ℝ) ≤ (t.val : ℝ) := Nat.cast_nonneg t.val
  constructor <;> linarith

private lemma tauSumSq_eq (H : ℕ) :
    (∑ t : Fin (2 * H), centeredTau H t ^ 2) =
      (2 * (H : ℝ)) * ((2 * (H : ℝ)) ^ 2 - 1) / 12 := by
  have hrange : ∀ m : ℕ,
      (∑ k ∈ Finset.range (2 * m), ((k : ℝ) - (m : ℝ) + 1 / 2) ^ 2) =
        (2 * (m : ℝ)) * ((2 * (m : ℝ)) ^ 2 - 1) / 12 := by
    intro m
    induction m with
    | zero =>
        norm_num
    | succ m ih =>
        have hstep : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ']
        have hmid :
            (∑ k ∈ Finset.range (2 * m),
              (((k + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) + 1 / 2) ^ 2) =
            ∑ k ∈ Finset.range (2 * m), ((k : ℝ) - (m : ℝ) + 1 / 2) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_one]
          ring
        rw [hmid, ih, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
          Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        ring
  unfold centeredTau
  rw [Fin.sum_univ_eq_sum_range (fun k => ((k : ℝ) - (H : ℝ) + 1 / 2) ^ 2) (2 * H)]
  exact hrange H

private lemma corrSum_one_eq_mfS0 (H : ℕ) (δ : ℝ) :
    (corrSum H δ 1).re = mfS0 H δ ∧ (corrSum H δ 1).im = 0 := by
  have hrew : corrSum H δ 1 =
      ∑ t : Fin (2 * H), Complex.exp (((-δ * centeredTau H t : ℝ) : ℂ) * Complex.I) := by
    unfold corrSum
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : t.val < H
    · rw [if_pos h, one_mul]
    · rw [if_neg h, Int.cast_one, one_mul]
  constructor
  · rw [hrew, Complex.re_sum]
    unfold mfS0
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [exp_real_mul_I_re]
    have hn : -δ * centeredTau H t = -(δ * centeredTau H t) := by ring
    rw [hn, Real.cos_neg]
  · rw [hrew, Complex.im_sum]
    have hsum_neg :
        (∑ t : Fin (2 * H), Real.sin (-δ * centeredTau H t)) =
          -(∑ t : Fin (2 * H), Real.sin (-δ * centeredTau H t)) := by
      have hbij :
          (∑ t : Fin (2 * H), Real.sin (-δ * centeredTau H t)) =
            ∑ t : Fin (2 * H), Real.sin (-δ * centeredTau H t.rev) := by
        refine Finset.sum_bij' (fun t _ => t.rev) (fun t _ => t.rev)
          (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
          (fun t _ => Fin.rev_rev t) (fun t _ => Fin.rev_rev t) (fun _ _ => rfl)
      rw [hbij]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [centeredTau_rev, show -δ * -centeredTau H t = -(-δ * centeredTau H t) by ring,
        Real.sin_neg]
    have him_eq :
        (∑ t : Fin (2 * H),
          (Complex.exp (((-δ * centeredTau H t : ℝ) : ℂ) * Complex.I)).im) =
        ∑ t : Fin (2 * H), Real.sin (-δ * centeredTau H t) :=
      Finset.sum_congr rfl fun t _ => exp_real_mul_I_im _
    rw [him_eq]
    linarith

private lemma mfC0_bounds : (0.993574 : ℝ) < mfC0 ∧ mfC0 < (0.993575 : ℝ) := by
  rcases pi_bounds_d4 with ⟨hlo, hhi⟩
  unfold mfC0
  constructor <;> nlinarith

private lemma mfS0_lower_bound {H : ℕ} (hH : 8 ≤ H) {δ : ℝ}
    (hδ : |δ| ≤ Real.pi / (16 * (H : ℝ))) :
    mfC0 * (2 * (H : ℝ)) ≤ mfS0 H δ := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hstep : mfS0 H δ ≥
      (2 * (H : ℝ)) - δ ^ 2 / 2 * (∑ t : Fin (2 * H), centeredTau H t ^ 2) := by
    unfold mfS0
    have hpt : ∀ t : Fin (2 * H),
        1 - δ ^ 2 / 2 * centeredTau H t ^ 2 ≤ Real.cos (δ * centeredTau H t) := by
      intro t
      have hc := cos_ge_taylor2 (δ * centeredTau H t)
      linarith [show (δ * centeredTau H t) ^ 2 / 2 = δ ^ 2 / 2 * centeredTau H t ^ 2 by ring]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun t _ => hpt t
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum] at hsum
    rw [Nat.cast_mul, Nat.cast_ofNat] at hsum
    exact hsum
  rw [tauSumSq_eq H] at hstep
  have hδ_sq : δ ^ 2 ≤ (Real.pi / (16 * (H : ℝ))) ^ 2 := by
    have h1 : δ ^ 2 = |δ| ^ 2 := (sq_abs δ).symm
    rw [h1]
    nlinarith [abs_nonneg δ]
  have hτ_le :
      (2 * (H : ℝ)) * ((2 * (H : ℝ)) ^ 2 - 1) / 12 ≤ (2 * (H : ℝ)) * ((H : ℝ) ^ 2 / 3) := by
    nlinarith
  have hτ_nn : 0 ≤ (2 * (H : ℝ)) * ((2 * (H : ℝ)) ^ 2 - 1) / 12 := by
    have h1 : (1 : ℝ) ≤ (2 * (H : ℝ)) ^ 2 := by nlinarith
    nlinarith
  have hprod :
      δ ^ 2 / 2 * ((2 * (H : ℝ)) * ((2 * (H : ℝ)) ^ 2 - 1) / 12) ≤
        ((Real.pi / (16 * (H : ℝ))) ^ 2 / 2) * ((2 * (H : ℝ)) * ((H : ℝ) ^ 2 / 3)) := by
    nlinarith
  have hsimp :
      ((Real.pi / (16 * (H : ℝ))) ^ 2 / 2) * ((2 * (H : ℝ)) * ((H : ℝ) ^ 2 / 3)) =
        (Real.pi / 16) ^ 2 / 6 * (2 * (H : ℝ)) := by
    field_simp [hH_pos.ne']
    ring
  unfold mfC0
  linarith

private lemma corrSum_neg_telescoping (H : ℕ) (δ : ℝ) :
    2 * |Real.sin (δ / 2)| * ‖corrSum H δ (-1)‖ = 4 * Real.sin ((H : ℝ) * δ / 2) ^ 2 := by
  have hsum_add : ∀ (a b : ℕ) (f : ℕ → ℂ),
      (∑ k ∈ Finset.range (a + b), f k) =
        (∑ k ∈ Finset.range a, f k) + ∑ k ∈ Finset.range b, f (a + k) :=
    fun a b f => Finset.sum_range_add f a b
  have hfac :
      corrSum H δ (-1) =
        (1 - Complex.exp (((-(H : ℝ) * δ : ℝ) : ℂ) * Complex.I)) *
          ∑ k ∈ Finset.range H,
            Complex.exp (((-δ * ((k : ℝ) - (H : ℝ) + 1 / 2) : ℝ) : ℂ) * Complex.I) := by
    unfold corrSum centeredTau
    rw [Fin.sum_univ_eq_sum_range
      (fun k => (if k < H then (1 : ℂ) else (-1 : ℂ)) *
        Complex.exp (((-δ * ((k : ℝ) - (H : ℝ) + 1 / 2) : ℝ) : ℂ) * Complex.I)) (2 * H)]
    rw [show 2 * H = H + H by omega, hsum_add]
    have hL :
        (∑ k ∈ Finset.range H,
          (if k < H then (1 : ℂ) else (-1 : ℂ)) *
            Complex.exp (((-δ * ((k : ℝ) - (H : ℝ) + 1 / 2) : ℝ) : ℂ) * Complex.I)) =
        ∑ k ∈ Finset.range H,
          Complex.exp (((-δ * ((k : ℝ) - (H : ℝ) + 1 / 2) : ℝ) : ℂ) * Complex.I) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [if_pos hk, one_mul]
    have hR :
        (∑ k ∈ Finset.range H,
          (if H + k < H then (1 : ℂ) else (-1 : ℂ)) *
            Complex.exp (((-δ * (((H + k : ℕ) : ℝ) - (H : ℝ) + 1 / 2) : ℝ) : ℂ) * Complex.I)) =
        -Complex.exp (((-(H : ℝ) * δ : ℝ) : ℂ) * Complex.I) *
          ∑ k ∈ Finset.range H,
            Complex.exp (((-δ * ((k : ℝ) - (H : ℝ) + 1 / 2) : ℝ) : ℂ) * Complex.I) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hnot : ¬ (H + k < H) := by omega
      rw [if_neg hnot]
      have hrew :
          Complex.exp (((-δ * (((H + k : ℕ) : ℝ) - (H : ℝ) + 1 / 2) : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((-(H : ℝ) * δ : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((-δ * ((k : ℝ) - (H : ℝ) + 1 / 2) : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        have harg : -δ * (((H + k : ℕ) : ℝ) - (H : ℝ) + 1 / 2) =
            -(H : ℝ) * δ + -δ * ((k : ℝ) - (H : ℝ) + 1 / 2) := by
          rw [Nat.cast_add]; ring
        rw [harg, Complex.ofReal_add, add_mul]
      rw [hrew]
      ring
    rw [hL, hR]
    ring
  have htele : ∀ (m : ℕ) (c : ℝ),
      (Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((-(δ / 2) : ℝ) : ℂ) * Complex.I)) *
          (∑ k ∈ Finset.range m,
            Complex.exp (((-δ * ((k : ℝ) + c + 1 / 2) : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((-δ * c : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((-δ * ((m : ℝ) + c) : ℝ) : ℂ) * Complex.I) := by
    intro m c
    induction m with
    | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.cast_zero, zero_add, sub_self]
    | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have hterm :
            (Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((-(δ / 2) : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((-δ * ((m : ℝ) + c + 1 / 2) : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((-δ * ((m : ℝ) + c) : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((-δ * (((m + 1 : ℕ) : ℝ) + c) : ℝ) : ℂ) * Complex.I) := by
          rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add]
          have h1 :
              ((δ / 2 : ℝ) : ℂ) * Complex.I +
                ((-δ * ((m : ℝ) + c + 1 / 2) : ℝ) : ℂ) * Complex.I =
              ((-δ * ((m : ℝ) + c) : ℝ) : ℂ) * Complex.I := by
            rw [← add_mul, ← Complex.ofReal_add]
            congr 1; ring
          have h2 :
              ((-(δ / 2) : ℝ) : ℂ) * Complex.I +
                ((-δ * ((m : ℝ) + c + 1 / 2) : ℝ) : ℂ) * Complex.I =
              ((-δ * (((m + 1 : ℕ) : ℝ) + c) : ℝ) : ℂ) * Complex.I := by
            rw [← add_mul, ← Complex.ofReal_add, Nat.cast_add, Nat.cast_one]
            congr 1; ring
          rw [h1, h2]
        rw [hterm]
        ring
  have hprod :
      (Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((-(δ / 2) : ℝ) : ℂ) * Complex.I)) * corrSum H δ (-1) =
      (1 - Complex.exp (((-(H : ℝ) * δ : ℝ) : ℂ) * Complex.I)) *
        (Complex.exp ((((H : ℝ) * δ : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [hfac]
    have hcomm :
        (Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((-(δ / 2) : ℝ) : ℂ) * Complex.I)) *
          ((1 - Complex.exp (((-(H : ℝ) * δ : ℝ) : ℂ) * Complex.I)) *
            ∑ k ∈ Finset.range H,
              Complex.exp (((-δ * ((k : ℝ) - (H : ℝ) + 1 / 2) : ℝ) : ℂ) * Complex.I)) =
        (1 - Complex.exp (((-(H : ℝ) * δ : ℝ) : ℂ) * Complex.I)) *
          ((Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((-(δ / 2) : ℝ) : ℂ) * Complex.I)) *
            ∑ k ∈ Finset.range H,
              Complex.exp (((-δ * ((k : ℝ) + (-(H : ℝ)) + 1 / 2) : ℝ) : ℂ) * Complex.I)) := by
      congr 1
      · ring_nf
      · refine Finset.sum_congr rfl fun k _ => ?_
        ring_nf
    rw [hcomm, htele H (-(H : ℝ))]
    have hz1 : -δ * (-(H : ℝ)) = (H : ℝ) * δ := by ring
    have hz2 : -δ * ((H : ℝ) + -(H : ℝ)) = 0 := by ring
    rw [hz1, hz2, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  have hn := congrArg (fun z : ℂ => ‖z‖) hprod
  rw [Complex.norm_mul, Complex.norm_mul, complex_norm_exp_sub_exp_neg (δ / 2),
    show (-(H : ℝ) * δ : ℝ) = -((H : ℝ) * δ) by ring,
    complex_norm_one_sub_exp_neg ((H : ℝ) * δ),
    complex_norm_exp_sub_one ((H : ℝ) * δ)] at hn
  have hsq :
      (2 * |Real.sin ((H : ℝ) * δ / 2)|) * (2 * |Real.sin ((H : ℝ) * δ / 2)|) =
        4 * Real.sin ((H : ℝ) * δ / 2) ^ 2 := by
    have ha := sq_abs (Real.sin ((H : ℝ) * δ / 2))
    nlinarith
  linarith

private lemma corrSum_neg_norm_shift_2pi (H : ℕ) (δ : ℝ) (k : ℤ) :
    ‖corrSum H (δ - (k : ℝ) * (2 * Real.pi)) (-1)‖ = ‖corrSum H δ (-1)‖ := by
  have hsign : ∀ t : Fin (2 * H),
      Complex.exp (((-(δ - (k : ℝ) * (2 * Real.pi)) * centeredTau H t : ℝ) : ℂ) * Complex.I) =
        (if k % 2 = 0 then (1 : ℂ) else (-1 : ℂ)) *
          Complex.exp (((-δ * centeredTau H t : ℝ) : ℂ) * Complex.I) := by
    intro t
    have harg : -(δ - (k : ℝ) * (2 * Real.pi)) * centeredTau H t =
        (((k * (t.val : ℤ) - k * (H : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) +
          ((k : ℝ) * Real.pi) + (-δ * centeredTau H t) := by
      unfold centeredTau
      push_cast
      ring
    rw [harg, Complex.ofReal_add, Complex.ofReal_add, add_mul, add_mul,
      Complex.exp_add, Complex.exp_add, exp_int_two_pi_mul_I, one_mul]
    congr 1
    have hpar : Complex.exp (((k : ℝ) * Real.pi : ℂ) * Complex.I) =
        if k % 2 = 0 then (1 : ℂ) else (-1 : ℂ) := by
      by_cases hev : k % 2 = 0
      · rw [if_pos hev]
        have hk2 : k = 2 * (k / 2) := by omega
        have hrew : ((k : ℝ) * Real.pi : ℝ) = ((k / 2 : ℤ) : ℝ) * (2 * Real.pi) := by
          rw [hk2]; push_cast; ring
        have hcast : ((k : ℝ) * Real.pi : ℂ) = (((k : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, hrew]
        exact exp_int_two_pi_mul_I (k / 2)
      · rw [if_neg hev]
        have hk2 : k = 2 * (k / 2) + 1 := by omega
        have hrew : ((k : ℝ) * Real.pi : ℝ) = ((k / 2 : ℤ) : ℝ) * (2 * Real.pi) + Real.pi := by
          rw [hk2]; push_cast; ring
        have hcast : ((k : ℝ) * Real.pi : ℂ) = (((k : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, hrew, Complex.ofReal_add, add_mul, Complex.exp_add,
          exp_int_two_pi_mul_I (k / 2), Complex.exp_pi_mul_I, one_mul]
    convert hpar using 2
    push_cast; rfl
  have hfac :
      corrSum H (δ - (k : ℝ) * (2 * Real.pi)) (-1) =
        (if k % 2 = 0 then (1 : ℂ) else (-1 : ℂ)) * corrSum H δ (-1) := by
    unfold corrSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hsign t]
    ring
  rw [hfac, Complex.norm_mul]
  by_cases hev : k % 2 = 0
  · rw [if_pos hev, norm_one, one_mul]
  · rw [if_neg hev, norm_neg, norm_one, one_mul]

private lemma corrSum_neg_norm_neg (H : ℕ) (δ : ℝ) :
    ‖corrSum H (-δ) (-1)‖ = ‖corrSum H δ (-1)‖ := by
  have hconj : corrSum H (-δ) (-1) = starRingEnd ℂ (corrSum H δ (-1)) := by
    unfold corrSum
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, conj_exp_mul_I]
    have hcoeff :
        starRingEnd ℂ (if t.val < H then (1 : ℂ) else ((-1 : ℤ) : ℂ)) =
          if t.val < H then (1 : ℂ) else ((-1 : ℤ) : ℂ) := by
      by_cases h : t.val < H
      · rw [if_pos h, map_one]
      · rw [if_neg h, Int.cast_neg, Int.cast_one, map_neg, map_one]
    rw [hcoeff]
    congr 2
    ring
  rw [hconj, Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply,
    Complex.conj_re, Complex.conj_im]
  ring_nf

private lemma wrong_branch_ceil_Icc {H : ℕ} (hH : 8 ≤ H) (δ : ℝ) :
    ‖corrSum H δ (-1)‖ ≤ (3 / 4 : ℝ) * (2 * (H : ℝ)) := by
  have hH_r : (8 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith
  rcases pi_bounds_d4 with ⟨hpi_lo, hpi_hi⟩
  have hc0_lo : (0.993574 : ℝ) < mfC0 := mfC0_bounds.1
  -- Reduce δ mod 2π to r ∈ [-π, π), then to |r| ∈ [0, π]
  let k : ℤ := Int.floor (δ / (2 * Real.pi) + 1 / 2)
  let r : ℝ := δ - (k : ℝ) * (2 * Real.pi)
  have h2pi_pos : 0 < 2 * Real.pi := by linarith
  have hlo_m : (k : ℝ) * (2 * Real.pi) ≤ (δ / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) :=
    mul_le_mul_of_nonneg_right (Int.floor_le _) h2pi_pos.le
  have hhi_m : (δ / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) < ((k : ℝ) + 1) * (2 * Real.pi) :=
    mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) h2pi_pos
  have hsimp : (δ / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) = δ + Real.pi := by
    rw [add_mul, div_mul_cancel₀ δ h2pi_pos.ne']; ring
  rw [hsimp] at hlo_m hhi_m
  have hr_abs_le : |r| ≤ Real.pi := by
    rw [abs_le]
    exact ⟨by dsimp only [r]; linarith, by dsimp only [r]; linarith⟩
  have hnorm_eq : ‖corrSum H δ (-1)‖ = ‖corrSum H |r| (-1)‖ := by
    have h1 : ‖corrSum H r (-1)‖ = ‖corrSum H δ (-1)‖ := corrSum_neg_norm_shift_2pi H δ k
    rw [← h1]
    by_cases hr : 0 ≤ r
    · rw [abs_of_nonneg hr]
    · rw [abs_of_neg (lt_of_not_ge hr), corrSum_neg_norm_neg]
  rw [hnorm_eq]
  set x : ℝ := |r| / 2
  have hx0 : 0 ≤ x := by dsimp only [x]; positivity
  have hx_pi2 : x ≤ Real.pi / 2 := by dsimp only [x]; linarith
  by_cases hx_zero : x = 0
  · have hr0 : |r| = 0 := by dsimp only [x] at hx_zero; linarith
    rw [hr0]
    have hzero_sum : corrSum H 0 (-1) = 0 := by
      unfold corrSum
      have hraw :
          (∑ j : Fin (2 * H),
            (if j.val < H then (1 : ℂ) else ((-1 : ℤ) : ℂ)) *
              Complex.exp (((-(0 : ℝ) * centeredTau H j : ℝ) : ℂ) * Complex.I)) =
          ∑ j : Fin (2 * H), (if j.val < H then (1 : ℂ) else (-1 : ℂ)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hz : (-(0 : ℝ) * centeredTau H j : ℝ) = 0 := by ring
        rw [hz, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
        by_cases hj : j.val < H
        · rw [if_pos hj, if_pos hj]
        · rw [if_neg hj, if_neg hj, Int.cast_neg, Int.cast_one]
      have hrange0 :
          (∑ j : Fin (2 * H), (if j.val < H then (1 : ℂ) else (-1 : ℂ))) =
            ∑ j ∈ Finset.range (2 * H), (if j < H then (1 : ℂ) else (-1 : ℂ)) :=
        Fin.sum_univ_eq_sum_range (fun j => if j < H then (1 : ℂ) else (-1 : ℂ)) (2 * H)
      rw [hraw, hrange0, show 2 * H = H + H by omega, Finset.sum_range_add]
      have hL0 : (∑ j ∈ Finset.range H, if j < H then (1 : ℂ) else (-1 : ℂ)) = (H : ℂ) := by
        rw [Finset.sum_congr rfl (fun j hj => by rw [Finset.mem_range] at hj; rw [if_pos hj])]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hR0 : (∑ j ∈ Finset.range H, if H + j < H then (1 : ℂ) else (-1 : ℂ)) = -(H : ℂ) := by
        rw [Finset.sum_congr rfl (fun j _ => by rw [if_neg (by omega)])]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_neg, mul_one]
      rw [hL0, hR0]
      ring
    rw [hzero_sum, norm_zero]
    positivity
  · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_zero)
    have hsinx_pos : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith)
    have htele := corrSum_neg_telescoping H |r|
    have hdiv_eq : Real.sin x * ‖corrSum H |r| (-1)‖ = 2 * Real.sin ((H : ℝ) * x) ^ 2 := by
      have hx_rw : |r| / 2 = x := rfl
      have hHx_rw : (H : ℝ) * |r| / 2 = (H : ℝ) * x := by dsimp only [x]; ring
      rw [hx_rw, hHx_rw, abs_of_pos hsinx_pos] at htele
      linarith
    have hnorm_div : ‖corrSum H |r| (-1)‖ = 2 * Real.sin ((H : ℝ) * x) ^ 2 / Real.sin x := by
      rw [eq_div_iff hsinx_pos.ne']
      linarith
    rw [hnorm_div]
    -- Show goal: 2 * sin(Hx)^2 / sin(x) <= (3/4)*(2*H), i.e., sin(Hx)^2 <= (3/4)*H*sin(x)
    have hgoal_iff :
        2 * Real.sin ((H : ℝ) * x) ^ 2 ≤ (3 / 4 : ℝ) * (2 * (H : ℝ)) * Real.sin x →
          2 * Real.sin ((H : ℝ) * x) ^ 2 / Real.sin x ≤ (3 / 4 : ℝ) * (2 * (H : ℝ)) := by
      intro h; exact (div_le_iff₀ hsinx_pos).mpr h
    apply hgoal_iff
    by_cases htail : Real.pi / (2 * (H : ℝ)) ≤ x
    · -- Tail region x ∈ [π/(2H), π/2]
      have hbase_le : Real.pi / (2 * (H : ℝ)) ≤ Real.pi / 16 := by
        have h1 : (16 : ℝ) ≤ 2 * (H : ℝ) := by linarith
        exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h1
      have hsin_mono : Real.sin (Real.pi / (2 * (H : ℝ))) ≤ Real.sin x :=
        sin_monotone_Icc_pi_div_two (by positivity) htail hx_pi2
      have hsin_lb : Real.pi / (2 * (H : ℝ)) * mfC0 ≤ Real.sin (Real.pi / (2 * (H : ℝ))) := by
        have ht := sin_ge_taylor3 (by positivity : 0 ≤ Real.pi / (2 * (H : ℝ)))
        have hsq : (Real.pi / (2 * (H : ℝ))) ^ 2 ≤ (Real.pi / 16) ^ 2 := by
          nlinarith [div_pos Real.pi_pos (by linarith : (0 : ℝ) < 2 * (H : ℝ))]
        have hfac :
            Real.pi / (2 * (H : ℝ)) - (Real.pi / (2 * (H : ℝ))) ^ 3 / 6 =
              Real.pi / (2 * (H : ℝ)) * (1 - (Real.pi / (2 * (H : ℝ))) ^ 2 / 6) := by ring
        unfold mfC0
        nlinarith [div_pos Real.pi_pos (by linarith : (0 : ℝ) < 2 * (H : ℝ))]
      have hHsin : (Real.pi / 2) * mfC0 ≤ (H : ℝ) * Real.sin x := by
        have hmul := mul_le_mul_of_nonneg_left (le_trans hsin_lb hsin_mono) hH_pos.le
        have hrew : (H : ℝ) * (Real.pi / (2 * (H : ℝ)) * mfC0) = (Real.pi / 2) * mfC0 := by
          field_simp [hH_pos.ne']
        rwa [hrew] at hmul
      have hsin_sq_le_one : Real.sin ((H : ℝ) * x) ^ 2 ≤ 1 := by
        have hsq := Real.sin_sq_add_cos_sq ((H : ℝ) * x)
        nlinarith [sq_nonneg (Real.cos ((H : ℝ) * x))]
      have hcoef : (2 : ℝ) ≤ (3 / 2 : ℝ) * ((Real.pi / 2) * mfC0) := by nlinarith
      nlinarith
    · -- Main region u = H * x ∈ (0, π / 2)
      set u : ℝ := (H : ℝ) * x
      have hu_pos : 0 < u := mul_pos hH_pos hx_pos
      have hu_lt_pi2 : u < Real.pi / 2 := by
        have hx_lt : x < Real.pi / (2 * (H : ℝ)) := lt_of_not_ge htail
        have hmul := mul_lt_mul_of_pos_left hx_lt hH_pos
        have hrew : (H : ℝ) * (Real.pi / (2 * (H : ℝ))) = Real.pi / 2 := by
          field_simp [hH_pos.ne']
        rwa [hrew] at hmul
      have hx_le_16 : x ≤ Real.pi / 16 := by
        have hx_lt : x < Real.pi / (2 * (H : ℝ)) := lt_of_not_ge htail
        have h1 : Real.pi / (2 * (H : ℝ)) ≤ Real.pi / 16 :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
        linarith
      have hsinx_lb : x * mfC0 ≤ Real.sin x := by
        have ht := sin_ge_taylor3 hx0
        have hsq : x ^ 2 ≤ (Real.pi / 16) ^ 2 := by nlinarith
        have hfac : x - x ^ 3 / 6 = x * (1 - x ^ 2 / 6) := by ring
        unfold mfC0
        nlinarith
      have hHsinx : u * mfC0 ≤ (H : ℝ) * Real.sin x := by
        have hmul := mul_le_mul_of_nonneg_left hsinx_lb hH_pos.le
        have hrew : (H : ℝ) * (x * mfC0) = u * mfC0 := by dsimp only [u]; ring
        rwa [hrew] at hmul
      have hsinu_bound : Real.sin u ^ 2 ≤ (3 / 4 : ℝ) * mfC0 * u := by
        by_cases hmid : u ≤ (1.35 : ℝ)
        · have hsin_nn : 0 ≤ Real.sin u :=
            (Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith)).le
          have hs5 := sin_le_taylor5 hu_pos.le
          have hu2_le : u ^ 2 ≤ (1.35 : ℝ) ^ 2 := by nlinarith
          let c : ℝ := 151 / 1000
          let t : ℝ := c * u ^ 2
          have ht_nn : 0 ≤ t := by dsimp only [t, c]; positivity
          have ht_le1 : t ≤ 1 := by dsimp only [t, c]; nlinarith
          have hs_quad : Real.sin u ≤ u * (1 - t) := by
            have hcmp : u - u ^ 3 / 6 + u ^ 5 / 120 ≤ u * (1 - c * u ^ 2) := by
              have hdiff : u * (1 - c * u ^ 2) - (u - u ^ 3 / 6 + u ^ 5 / 120) =
                  u ^ 3 * ((1 / 6 - c) - u ^ 2 / 120) := by ring
              have hinner : 0 ≤ (1 / 6 - c) - u ^ 2 / 120 := by dsimp only [c]; linarith
              have hu3 : 0 ≤ u ^ 3 := by positivity
              nlinarith
            dsimp only [t]
            linarith
          have hsq_u : Real.sin u ^ 2 ≤ u ^ 2 * (1 - t) ^ 2 := by
            have h1 : 0 ≤ u * (1 - t) := by nlinarith
            nlinarith
          have hpoly_id :
              (256 : ℝ) - 3125 * t * (1 - t) ^ 4 =
                (5 * t - 1) ^ 2 * (5 * (1 - t) * ((5 * t - 13 / 2) ^ 2 + 23 / 4) + 16) := by
            ring
          have hpoly_nn : t * (1 - t) ^ 4 ≤ (256 / 3125 : ℝ) := by
            have hfac_nn : 0 ≤ (5 * t - 1) ^ 2 *
                (5 * (1 - t) * ((5 * t - 13 / 2) ^ 2 + 23 / 4) + 16) := by
              have h1 : 0 ≤ 1 - t := by linarith
              have h2 : 0 ≤ (5 * t - 13 / 2) ^ 2 + 23 / 4 := by positivity
              positivity
            linarith
          have hlhs_sq : (u * (1 - t) ^ 2) ^ 2 ≤ (2048 / 3775 : ℝ) := by
            have hrew : (u * (1 - t) ^ 2) ^ 2 = (t * (1 - t) ^ 4) / c := by
              dsimp only [t, c]; field_simp; ring
            rw [hrew]
            dsimp only [c]
            linarith
          have hrhs_sq : (2048 / 3775 : ℝ) ≤ ((3 / 4 : ℝ) * mfC0) ^ 2 := by nlinarith
          have hu_bd : u * (1 - t) ^ 2 ≤ (3 / 4 : ℝ) * mfC0 := by
            have h1 : 0 ≤ (3 / 4 : ℝ) * mfC0 := by linarith
            nlinarith
          have hmul_u := mul_le_mul_of_nonneg_left hu_bd hu_pos.le
          nlinarith
        · have hu_ge : (1.35 : ℝ) < u := lt_of_not_ge hmid
          have hsin_sq_le_one : Real.sin u ^ 2 ≤ 1 := by
            have hsq := Real.sin_sq_add_cos_sq u
            nlinarith [sq_nonneg (Real.cos u)]
          have hcmp : (1 : ℝ) ≤ (3 / 4 : ℝ) * mfC0 * (1.35 : ℝ) := by nlinarith
          nlinarith
      nlinarith

private lemma mf_concavity_on_grid {H : ℕ} (hH : 8 ≤ H) {δ : ℝ}
    (hδ : |δ| ≤ Real.pi / (16 * (H : ℝ))) :
    HasDerivAt (fun x : ℝ => mfS0 H x ^ 2) (-2 * mfS0 H δ * mfS1 H δ) δ ∧
    HasDerivAt (fun x : ℝ => -2 * mfS0 H x * mfS1 H x) (mfJ2 H δ) δ ∧
    mfS1 H δ ^ 2 * 74 < -(mfS0 H δ * mfS2 H δ) ∧
    mfJ2 H δ < 0 := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  rcases pi_bounds_d4 with ⟨_, hpi_hi⟩
  have hS0_deriv : ∀ x : ℝ, HasDerivAt (mfS0 H) (-mfS1 H x) x := by
    intro x
    have hterm : ∀ t : Fin (2 * H),
        HasDerivAt (fun u : ℝ => Real.cos (u * centeredTau H t))
          (-(centeredTau H t * Real.sin (x * centeredTau H t))) x := by
      intro t
      have hin : HasDerivAt (fun u : ℝ => u * centeredTau H t) (centeredTau H t) x := by
        simpa using (hasDerivAt_id x).mul_const (centeredTau H t)
      have hc := (Real.hasDerivAt_cos (x * centeredTau H t)).comp x hin
      have hval : -Real.sin (x * centeredTau H t) * centeredTau H t =
          -(centeredTau H t * Real.sin (x * centeredTau H t)) := by ring
      rw [hval] at hc
      exact hc
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun t _ => hterm t
    unfold mfS0 mfS1
    rwa [← Finset.sum_neg_distrib] at hsum
  have hS1_deriv : ∀ x : ℝ, HasDerivAt (mfS1 H) (-mfS2 H x) x := by
    intro x
    have hterm : ∀ t : Fin (2 * H),
        HasDerivAt (fun u : ℝ => centeredTau H t * Real.sin (u * centeredTau H t))
          (centeredTau H t ^ 2 * Real.cos (x * centeredTau H t)) x := by
      intro t
      have hin : HasDerivAt (fun u : ℝ => u * centeredTau H t) (centeredTau H t) x := by
        simpa using (hasDerivAt_id x).mul_const (centeredTau H t)
      have hs := ((Real.hasDerivAt_sin (x * centeredTau H t)).comp x hin).const_mul (centeredTau H t)
      have hval : centeredTau H t * (Real.cos (x * centeredTau H t) * centeredTau H t) =
          centeredTau H t ^ 2 * Real.cos (x * centeredTau H t) := by ring
      rw [hval] at hs
      exact hs
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun t _ => hterm t
    unfold mfS1 mfS2
    rwa [neg_neg]
  have hd1 : HasDerivAt (fun x : ℝ => mfS0 H x ^ 2) (-2 * mfS0 H δ * mfS1 H δ) δ := by
    have h := (hS0_deriv δ).mul (hS0_deriv δ)
    have hf : (fun x : ℝ => mfS0 H x * mfS0 H x) = (fun x : ℝ => mfS0 H x ^ 2) := by
      funext x; ring
    have hv : -mfS1 H δ * mfS0 H δ + mfS0 H δ * -mfS1 H δ = -2 * mfS0 H δ * mfS1 H δ := by ring
    rw [hf, hv] at h
    exact h
  have hd2 : HasDerivAt (fun x : ℝ => -2 * mfS0 H x * mfS1 H x) (mfJ2 H δ) δ := by
    have h := ((hS0_deriv δ).const_mul (-2 : ℝ)).mul (hS1_deriv δ)
    have hv : (-2 * -mfS1 H δ) * mfS1 H δ + (-2 * mfS0 H δ) * (-mfS2 H δ) = mfJ2 H δ := by
      unfold mfJ2; ring
    rw [hv] at h
    exact h
  -- Lower bound cos(δ * τ) ≥ 1 - (3.1416/16)^2 / 2
  set clb : ℝ := 1 - (3.1416 / 16 : ℝ) ^ 2 / 2
  have hclb_pos : 0 < clb := by dsimp only [clb]; norm_num
  have hcos_pt : ∀ t : Fin (2 * H), clb ≤ Real.cos (δ * centeredTau H t) := by
    intro t
    have hdt : |δ * centeredTau H t| ≤ (3.1416 / 16 : ℝ) := by
      rw [abs_mul]
      have htau : |centeredTau H t| ≤ (H : ℝ) := (abs_centeredTau_lt H t).le
      have h1 : |δ| * |centeredTau H t| ≤ (Real.pi / (16 * (H : ℝ))) * (H : ℝ) :=
        mul_le_mul hδ htau (abs_nonneg _) (by positivity)
      have h2 : (Real.pi / (16 * (H : ℝ))) * (H : ℝ) = Real.pi / 16 := by
        field_simp [hH_pos.ne']
      linarith
    have hsq : (δ * centeredTau H t) ^ 2 ≤ (3.1416 / 16 : ℝ) ^ 2 := by
      rw [← sq_abs (δ * centeredTau H t)]
      nlinarith [abs_nonneg (δ * centeredTau H t)]
    have ht := cos_ge_taylor2 (δ * centeredTau H t)
    dsimp only [clb]
    linarith
  have hS0_lb : clb * (2 * (H : ℝ)) ≤ mfS0 H δ := by
    unfold mfS0
    have hs := Finset.sum_le_sum (s := Finset.univ) fun t _ => hcos_pt t
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat] at hs
    linarith
  set T2 : ℝ := ∑ t : Fin (2 * H), centeredTau H t ^ 2
  have hT2_eq : T2 = (2 * (H : ℝ)) * ((2 * (H : ℝ)) ^ 2 - 1) / 12 := tauSumSq_eq H
  have hH_r : (8 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hT2_pos : 0 < T2 := by rw [hT2_eq]; nlinarith
  have hS2_lb : clb * T2 ≤ -mfS2 H δ := by
    unfold mfS2
    rw [neg_neg]
    have hs : (∑ t : Fin (2 * H), clb * centeredTau H t ^ 2) ≤
        ∑ t : Fin (2 * H), centeredTau H t ^ 2 * Real.cos (δ * centeredTau H t) :=
      Finset.sum_le_sum fun t _ => by nlinarith [hcos_pt t, sq_nonneg (centeredTau H t)]
    rw [← Finset.mul_sum] at hs
    exact hs
  have hS1_ub : |mfS1 H δ| ≤ |δ| * T2 := by
    unfold mfS1
    calc |∑ t : Fin (2 * H), centeredTau H t * Real.sin (δ * centeredTau H t)|
        ≤ ∑ t : Fin (2 * H), |centeredTau H t * Real.sin (δ * centeredTau H t)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t : Fin (2 * H), |δ| * centeredTau H t ^ 2 := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [abs_mul]
          have hsin := abs_sin_le_abs (δ * centeredTau H t)
          rw [abs_mul] at hsin
          have hsq : |centeredTau H t| * |centeredTau H t| = centeredTau H t ^ 2 := by
            rw [← sq, sq_abs]
          nlinarith [abs_nonneg (centeredTau H t), abs_nonneg δ]
      _ = |δ| * T2 := by rw [← Finset.mul_sum]
  have hS1_sq : mfS1 H δ ^ 2 ≤ ((3.1416 : ℝ) ^ 2 / 768) * ((2 * (H : ℝ)) * T2) := by
    have h1 : mfS1 H δ ^ 2 ≤ (|δ| * T2) ^ 2 := by
      rw [← sq_abs (mfS1 H δ)]
      nlinarith [abs_nonneg (mfS1 H δ), abs_nonneg δ]
    have hδ_le_hi : |δ| ≤ (3.1416 : ℝ) / (16 * (H : ℝ)) :=
      le_trans hδ (div_le_div_of_nonneg_right hpi_hi.le (by positivity))
    have hδ_sq : δ ^ 2 ≤ ((3.1416 : ℝ) / (16 * (H : ℝ))) ^ 2 := by
      rw [← sq_abs δ]
      nlinarith [abs_nonneg δ]
    have hT2_le : T2 ≤ (2 * (H : ℝ)) * (4 * (H : ℝ) ^ 2 / 12) := by
      rw [hT2_eq]; nlinarith
    have hfactor :
        ((3.1416 : ℝ) / (16 * (H : ℝ))) ^ 2 * ((2 * (H : ℝ)) * (4 * (H : ℝ) ^ 2 / 12)) =
          ((3.1416 : ℝ) ^ 2 / 768) * (2 * (H : ℝ)) := by
      field_simp [hH_pos.ne']; ring
    have h2 : (|δ| * T2) ^ 2 = (δ ^ 2 * T2) * T2 := by rw [mul_pow, sq_abs]; ring
    have h3 : δ ^ 2 * T2 ≤ ((3.1416 : ℝ) ^ 2 / 768) * (2 * (H : ℝ)) := by
      calc δ ^ 2 * T2
          ≤ ((3.1416 : ℝ) / (16 * (H : ℝ))) ^ 2 * ((2 * (H : ℝ)) * (4 * (H : ℝ) ^ 2 / 12)) :=
            mul_le_mul hδ_sq hT2_le hT2_pos.le (by positivity)
        _ = ((3.1416 : ℝ) ^ 2 / 768) * (2 * (H : ℝ)) := hfactor
    nlinarith
  have hprod_lb : clb ^ 2 * ((2 * (H : ℝ)) * T2) ≤ -(mfS0 H δ * mfS2 H δ) := by
    have hrew : -(mfS0 H δ * mfS2 H δ) = mfS0 H δ * (-mfS2 H δ) := by ring
    rw [hrew]
    have hmul := mul_le_mul hS0_lb hS2_lb (by positivity : 0 ≤ clb * T2)
      (by linarith [mul_pos hclb_pos (by linarith : (0 : ℝ) < 2 * (H : ℝ))])
    linarith
  have hrat : 74 * ((3.1416 : ℝ) ^ 2 / 768) < clb ^ 2 := by
    dsimp only [clb]; norm_num
  have hwt_pos : 0 < (2 * (H : ℝ)) * T2 := mul_pos (by linarith) hT2_pos
  have h74 : mfS1 H δ ^ 2 * 74 < -(mfS0 H δ * mfS2 H δ) := by nlinarith
  have hJ2_neg : mfJ2 H δ < 0 := by unfold mfJ2; nlinarith [sq_nonneg (mfS1 H δ)]
  exact ⟨hd1, hd2, h74, hJ2_neg⟩

/-- **Theorem 3 (`mf_8w_grid_branch_margin_and_concavity`)**:
For all even windows `W = 2 * H ≥ 16`:
1. `0.993574 < mfC0 < 0.993575` vs wrong-branch ceiling `3 / 4 = 0.75`;
2. On the `8W`-FFT grid (`|ν_g - ν₀| ≤ π / (16 * H)`), `‖corrSum H (ν_g - ν₀) 1‖ ≥ mfC0 * W`
   and `(corrSum H δ 1).re = mfS0 H δ`, `(corrSum H δ 1).im = 0`;
3. Across ALL `δ : ℝ`, the wrong-sign branch satisfies `‖corrSum H δ (-1)‖ ≤ (3 / 4) * W`;
4. Deterministic `ℓ₂` lock-in radius `(mfC0 - 3 / 4) / 2 > 0.121787` and contrast floor
   `(mfC0² - 9 / 16) / (mfC0² + 9 / 16) > 0.274`;
5. Exact derivatives and strict concavity `J''(δ) < 0` on `|δ| ≤ π / (16 * H)` with `> 74×`
   curvature margin (`S₁(δ)² * 74 < -S₀(δ) * S₂(δ)`). -/
theorem mf_8w_grid_branch_margin_and_concavity (H : ℕ) (hH : 8 ≤ H) :
    ((0.993574 : ℝ) < mfC0 ∧ mfC0 < (0.993575 : ℝ) ∧ (3 / 4 : ℝ) < mfC0) ∧
    (∀ ν₀ ν_g : ℝ, |ν_g - ν₀| ≤ Real.pi / (16 * (H : ℝ)) →
      mfC0 * (2 * (H : ℝ)) ≤ ‖corrSum H (ν_g - ν₀) 1‖ ∧
      (corrSum H (ν_g - ν₀) 1).re = mfS0 H (ν_g - ν₀) ∧
      (corrSum H (ν_g - ν₀) 1).im = 0) ∧
    (∀ δ : ℝ, ‖corrSum H δ (-1)‖ ≤ (3 / 4 : ℝ) * (2 * (H : ℝ))) ∧
    ((0.121787 : ℝ) < (mfC0 - 3 / 4) / 2 ∧
      (0.274 : ℝ) < (mfC0 ^ 2 - 9 / 16) / (mfC0 ^ 2 + 9 / 16)) ∧
    (∀ δ : ℝ, |δ| ≤ Real.pi / (16 * (H : ℝ)) →
      HasDerivAt (fun x : ℝ => mfS0 H x ^ 2) (-2 * mfS0 H δ * mfS1 H δ) δ ∧
      HasDerivAt (fun x : ℝ => -2 * mfS0 H x * mfS1 H x) (mfJ2 H δ) δ ∧
      mfS1 H δ ^ 2 * 74 < -(mfS0 H δ * mfS2 H δ) ∧
      mfJ2 H δ < 0) := by
  rcases mfC0_bounds with ⟨hc_lo, hc_hi⟩
  refine ⟨⟨hc_lo, hc_hi, by linarith⟩, ?_, ?_, ?_, ?_⟩
  · intro ν₀ ν_g hgrid
    have hre := (corrSum_one_eq_mfS0 H (ν_g - ν₀)).1
    have him := (corrSum_one_eq_mfS0 H (ν_g - ν₀)).2
    have hlb := mfS0_lower_bound hH hgrid
    refine ⟨?_, hre, him⟩
    calc mfC0 * (2 * (H : ℝ))
        ≤ mfS0 H (ν_g - ν₀) := hlb
      _ = (corrSum H (ν_g - ν₀) 1).re := hre.symm
      _ ≤ ‖corrSum H (ν_g - ν₀) 1‖ := complex_re_le_norm _
  · intro δ
    exact wrong_branch_ceil_Icc hH δ
  · constructor
    · linarith
    · have hden_pos : 0 < mfC0 ^ 2 + 9 / 16 := by positivity
      rw [lt_div_iff₀ hden_pos]
      nlinarith
  · intro δ hδ
    exact mf_concavity_on_grid hH hδ

/-! ## Section 3: `K₄(ℤ₄)` `2^6 = 64` Edge-Subset Homomorphism & Discrete Coboundary Blindness -/

/-- Exact addition modulo 4 on `Fin 4`. -/
def z4Add (a b : Fin 4) : Fin 4 :=
  ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- Exact negation modulo 4 on `Fin 4`. -/
def z4Neg (a : Fin 4) : Fin 4 :=
  ⟨(4 - a.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- Exact subtraction modulo 4 on `Fin 4`. -/
def z4Sub (a b : Fin 4) : Fin 4 :=
  z4Add a (z4Neg b)

/-- Exact multiplication modulo 4 on `Fin 4`. -/
def z4Mul (a b : Fin 4) : Fin 4 :=
  ⟨(a.val * b.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- Directed mod-4 potential edge `k(i → j) = (p j - p i) mod 4`. -/
def edgeZ4 {n : ℕ} (p : Fin n → Fin 4) (i j : Fin n) : Fin 4 :=
  z4Sub (p j) (p i)

/-- Composite target sum `r = k(u → v) + k(w → z) + d (mod 4)`. -/
def targetSum (p : Fin 4 → Fin 4) (u v w z d : Fin 4) : Fin 4 :=
  z4Add (z4Add (edgeZ4 p u v) (edgeZ4 p w z)) d

/-- Pairwise distinctness of four nodes in `Fin 4`. -/
def FourDistinct (u v w z : Fin 4) : Prop :=
  u ≠ v ∧ u ≠ w ∧ u ≠ z ∧ v ≠ w ∧ v ≠ z ∧ w ≠ z

/-- Canonical 4-node potential constructor. -/
def mkState4 (p0 p1 p2 p3 : Fin 4) : Fin 4 → Fin 4 :=
  fun i => match i.val with
    | 0 => p0
    | 1 => p1
    | 2 => p2
    | _ => p3

/-- Exact count of states in `ℤ₄⁴` (`256` total) satisfying predicate `P`. -/
def countStates4 (P : (Fin 4 → Fin 4) → Bool) : ℕ :=
  ∑ p0 : Fin 4, ∑ p1 : Fin 4, ∑ p2 : Fin 4, ∑ p3 : Fin 4,
    if P (mkState4 p0 p1 p2 p3) then 1 else 0

/-- Endpoints `(u, v)` of the 6 undirected edges of `K₄`:
`0:(0,1), 1:(0,2), 2:(0,3), 3:(1,2), 4:(1,3), 5:(2,3)`. -/
def k4U (e : Fin 6) : Fin 4 :=
  match e.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 1
  | _ => 2

/-- Second endpoint of the 6 undirected edges of `K₄`. -/
def k4V (e : Fin 6) : Fin 4 :=
  match e.val with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 2
  | 4 => 3
  | _ => 3

/-- Observed edge vector on undirected subset `S : Fin 6 → Bool`. -/
def subsetKey (S : Fin 6 → Bool) (p : Fin 4 → Fin 4) : Fin 6 → Fin 4 :=
  fun e => if S e then edgeZ4 p (k4U e) (k4V e) else 0

/-- Boolean equality test on `subsetKey S p` and `subsetKey S q`. -/
def subsetKeyEq (S : Fin 6 → Bool) (p q : Fin 4 → Fin 4) : Bool :=
  (!S 0 || edgeZ4 p 0 1 == edgeZ4 q 0 1) &&
  (!S 1 || edgeZ4 p 0 2 == edgeZ4 q 0 2) &&
  (!S 2 || edgeZ4 p 0 3 == edgeZ4 q 0 3) &&
  (!S 3 || edgeZ4 p 1 2 == edgeZ4 q 1 2) &&
  (!S 4 || edgeZ4 p 1 3 == edgeZ4 q 1 3) &&
  (!S 5 || edgeZ4 p 2 3 == edgeZ4 q 2 3)

/-- Undirected adjacency closure check on `K₄` induced by edge subset `S`. -/
def k4Adj (S : Fin 6 → Bool) (u v : Fin 4) : Bool :=
  (u == v) ||
  (S 0 && ((u == 0 && v == 1) || (u == 1 && v == 0))) ||
  (S 1 && ((u == 0 && v == 2) || (u == 2 && v == 0))) ||
  (S 2 && ((u == 0 && v == 3) || (u == 3 && v == 0))) ||
  (S 3 && ((u == 1 && v == 2) || (u == 2 && v == 1))) ||
  (S 4 && ((u == 1 && v == 3) || (u == 3 && v == 1))) ||
  (S 5 && ((u == 2 && v == 3) || (u == 3 && v == 2)))

/-- One step of minimum-label propagation along `k4Adj S`. -/
def k4Relax (S : Fin 6 → Bool) (r : Fin 4 → Fin 4) (u : Fin 4) : Fin 4 :=
  let m0 := r u
  let m1 := if k4Adj S u 0 && (r 0).val < m0.val then r 0 else m0
  let m2 := if k4Adj S u 1 && (r 1).val < m1.val then r 1 else m1
  let m3 := if k4Adj S u 2 && (r 2).val < m2.val then r 2 else m2
  if k4Adj S u 3 && (r 3).val < m3.val then r 3 else m3

/-- Connected-component representative of node `u` in `(Fin 4, S)` (3 steps suffice for `n = 4`). -/
def k4Rep (S : Fin 6 → Bool) (u : Fin 4) : Fin 4 :=
  k4Relax S (k4Relax S (k4Relax S (fun x => x))) u

/-- Weight vector `c = (-1, +1, -1, +1) ≡ (3, 1, 3, 1) (mod 4)` for `comp1`: `k(0→1) + k(2→3)`. -/
def comp1Weight (x : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => 3
  | 1 => 1
  | 2 => 3
  | _ => 1

/-- Component weight sum `∑_{x : k4Rep S x = r} c_x (mod 4)`. -/
def k4CompSum (S : Fin 6 → Bool) (r : Fin 4) : Fin 4 :=
  z4Add
    (z4Add (if k4Rep S 0 == r then comp1Weight 0 else 0)
           (if k4Rep S 1 == r then comp1Weight 1 else 0))
    (z4Add (if k4Rep S 2 == r then comp1Weight 2 else 0)
           (if k4Rep S 3 == r then comp1Weight 3 else 0))

/-- Subset leaks 0 bits iff some connected component has weight sum `1` or `3 (mod 4)`. -/
def isZeroBitSubset (S : Fin 6 → Bool) : Bool :=
  (k4CompSum S 0 == 1 || k4CompSum S 0 == 3) ||
  (k4CompSum S 1 == 1 || k4CompSum S 1 == 3) ||
  (k4CompSum S 2 == 1 || k4CompSum S 2 == 3) ||
  (k4CompSum S 3 == 1 || k4CompSum S 3 == 3)

/-- Subset leaks 1 bit iff no component sum is odd and some component sum is `2 (mod 4)`. -/
def isOneBitSubset (S : Fin 6 → Bool) : Bool :=
  (!isZeroBitSubset S) &&
  ((k4CompSum S 0 == 2) || (k4CompSum S 1 == 2) || (k4CompSum S 2 == 2) || (k4CompSum S 3 == 2))

/-- Subset determines `comp1` deterministically (2 bits) iff every component sum is `0 (mod 4)`. -/
def isTwoBitSubset (S : Fin 6 → Bool) : Bool :=
  (!isZeroBitSubset S) && (!isOneBitSubset S)

/-- Bitmask decoding `Fin 64 → (Fin 6 → Bool)`. -/
def subsetOfMask (m : Fin 64) : Fin 6 → Bool :=
  fun e => ((m.val / (2 ^ e.val)) % 2) == 1

/-- Bitmask encoding `(Fin 6 → Bool) → Fin 64`. -/
def maskOfSubset (S : Fin 6 → Bool) : Fin 64 :=
  ⟨(if S 0 then 1 else 0) + (if S 1 then 2 else 0) + (if S 2 then 4 else 0) +
    (if S 3 then 8 else 0) + (if S 4 then 16 else 0) + (if S 5 then 32 else 0), by
    cases S 0 <;> cases S 1 <;> cases S 2 <;> cases S 3 <;> cases S 4 <;> cases S 5 <;> decide⟩

/-- Exact mutual information `I(K_S; R)` (in nats) of edge subset `S` for `comp1` over uniform `ℤ₄⁴`. -/
noncomputable def subsetMI4 (S : Fin 6 → Bool) (d : Fin 4) : ℝ :=
  (1 / 256 : ℝ) *
    ∑ p0 : Fin 4, ∑ p1 : Fin 4, ∑ p2 : Fin 4, ∑ p3 : Fin 4,
      let p := mkState4 p0 p1 p2 p3
      let ksz : ℝ := (countStates4 (fun q => subsetKeyEq S q p) : ℝ)
      ∑ t : Fin 4,
        let fsz : ℝ := (countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ)
        (fsz / ksz) * Real.log (4 * fsz / ksz)

private lemma z4Add_comm (a b : Fin 4) : z4Add a b = z4Add b a := by
  fin_cases a <;> fin_cases b <;> decide

private lemma z4Add_assoc (a b c : Fin 4) : z4Add (z4Add a b) c = z4Add a (z4Add b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma z4Add_zero (a : Fin 4) : z4Add a 0 = a := by
  fin_cases a <;> decide

private lemma z4Sub_add_cancel (a b : Fin 4) : z4Add (z4Sub a b) b = a := by
  fin_cases a <;> fin_cases b <;> decide

private lemma z4Add_sub_cancel (a b : Fin 4) : z4Sub (z4Add a b) b = a := by
  fin_cases a <;> fin_cases b <;> decide

private lemma z4Sub_self (a : Fin 4) : z4Sub a a = 0 := by
  fin_cases a <;> decide

private lemma z4Sub_eq_zero_iff (a b : Fin 4) : z4Sub a b = 0 ↔ a = b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma z4Sub_telescope_3 (a b c : Fin 4) :
    z4Add (z4Sub a b) (z4Sub b c) = z4Sub a c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma z4Sub_sub_cancel_mid (a b c : Fin 4) :
    z4Sub (z4Sub a b) (z4Sub c b) = z4Sub a c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma z4Add_swap4 (a b c d : Fin 4) :
    z4Add (z4Add a b) (z4Add c d) = z4Add (z4Add a c) (z4Add b d) := by
  rw [z4Add_assoc a b, ← z4Add_assoc b c d, z4Add_comm b c, z4Add_assoc c b d, ← z4Add_assoc a c]

private lemma z4Sub_eq_iff_edge_eq (pu pv qu qv : Fin 4) :
    z4Sub pv pu = z4Sub qv qu ↔ z4Sub pu qu = z4Sub pv qv := by
  fin_cases pu <;> fin_cases pv <;> fin_cases qu <;> fin_cases qv <;> decide

private lemma z4Add_eq_z4Add_sub (a b c d : Fin 4) :
    z4Sub (z4Add a b) (z4Add c d) = z4Add (z4Sub a c) (z4Sub b d) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private lemma z4Zero_add (a : Fin 4) : z4Add 0 a = a := by
  rw [z4Add_comm, z4Add_zero]

private lemma z4Mul_sub_distrib (m a b : Fin 4) :
    z4Sub (z4Mul m a) (z4Mul m b) = z4Mul m (z4Sub a b) := by
  fin_cases m <;> fin_cases a <;> fin_cases b <;> decide

private lemma z4Mul_add_distrib (m a b : Fin 4) :
    z4Add (z4Mul m a) (z4Mul m b) = z4Mul m (z4Add a b) := by
  fin_cases m <;> fin_cases a <;> fin_cases b <;> decide

private lemma z4Mul_zero (a : Fin 4) : z4Mul a 0 = 0 := by
  fin_cases a <;> decide

private lemma z4_one_mul (a : Fin 4) : z4Mul 1 a = a := by
  fin_cases a <;> decide

private lemma fin4_beq_self (a : Fin 4) : (a == a) = true := by
  fin_cases a <;> decide

private lemma fin4_beq_eq_true {a b : Fin 4} (h : a = b) : (a == b) = true := by
  subst h; exact fin4_beq_self a

private lemma fin4_beq_eq_false {a b : Fin 4} (h : a ≠ b) : (a == b) = false := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | rfl

private lemma fin4_beq_iff (a b : Fin 4) : (a == b) = true ↔ a = b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma mkState4_eta (p : Fin 4 → Fin 4) : mkState4 (p 0) (p 1) (p 2) (p 3) = p := by
  funext i
  fin_cases i <;> rfl

private lemma countStates4_eq_sum (P : (Fin 4 → Fin 4) → Bool) :
    countStates4 P = ∑ p : Fin 4 → Fin 4, if P p then 1 else 0 := by
  unfold countStates4
  symm
  let e : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → (Fin 4 → Fin 4) :=
    fun t => mkState4 t.1 t.2.1 t.2.2.1 t.2.2.2
  let inv : (Fin 4 → Fin 4) → (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
    fun p => (p 0, p 1, p 2, p 3)
  have hbij :
      (∑ p : Fin 4 → Fin 4, if P p then (1 : ℕ) else 0) =
        ∑ t : Fin 4 × Fin 4 × Fin 4 × Fin 4, if P (e t) then 1 else 0 := by
    refine Finset.sum_bij' (fun p _ => inv p) (fun t _ => e t)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun p _ => mkState4_eta p)
      (fun t _ => by rcases t with ⟨a, b, c, d⟩; rfl)
      (fun p _ => by dsimp only [e, inv]; rw [mkState4_eta p])
  rw [hbij, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rfl

private lemma countStates4_bij (P Q : (Fin 4 → Fin 4) → Bool)
    (f g : (Fin 4 → Fin 4) → (Fin 4 → Fin 4))
    (hfg : ∀ p, f (g p) = p) (hgf : ∀ p, g (f p) = p)
    (hPQ : ∀ p, P p = Q (f p)) :
    countStates4 P = countStates4 Q := by
  rw [countStates4_eq_sum, countStates4_eq_sum]
  refine Finset.sum_bij' (fun p _ => f p) (fun q _ => g q)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun p _ => hgf p) (fun q _ => hfg q) (fun p _ => by rw [hPQ p])

private lemma maskOfSubset_subsetOfMask (m : Fin 64) : maskOfSubset (subsetOfMask m) = m := by
  apply Fin.ext
  unfold maskOfSubset subsetOfMask
  dsimp only
  have hb0 : (if (m.val / 1 % 2 == 1) = true then 1 else 0) = m.val % 2 := by omega
  have hb1 : (if (m.val / 2 % 2 == 1) = true then 2 else 0) = 2 * ((m.val / 2) % 2) := by omega
  have hb2 : (if (m.val / 4 % 2 == 1) = true then 4 else 0) = 4 * ((m.val / 4) % 2) := by omega
  have hb3 : (if (m.val / 8 % 2 == 1) = true then 8 else 0) = 8 * ((m.val / 8) % 2) := by omega
  have hb4 : (if (m.val / 16 % 2 == 1) = true then 16 else 0) = 16 * ((m.val / 16) % 2) := by omega
  have hb5 : (if (m.val / 32 % 2 == 1) = true then 32 else 0) = 32 * ((m.val / 32) % 2) := by omega
  norm_num only [Nat.reducePow]
  have hm := m.isLt
  omega

private lemma subsetOfMask_maskOfSubset (S : Fin 6 → Bool) : subsetOfMask (maskOfSubset S) = S := by
  funext e
  fin_cases e <;>
    cases h0 : S 0 <;> cases h1 : S 1 <;> cases h2 : S 2 <;>
    cases h3 : S 3 <;> cases h4 : S 4 <;> cases h5 : S 5 <;>
    simp [subsetOfMask, maskOfSubset, h0, h1, h2, h3, h4, h5]

private lemma sum_subsets_eq_sum_mask (f : (Fin 6 → Bool) → ℕ) :
    (∑ S : Fin 6 → Bool, f S) = ∑ m : Fin 64, f (subsetOfMask m) := by
  refine Finset.sum_bij' (fun S _ => maskOfSubset S) (fun m _ => subsetOfMask m)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun S _ => subsetOfMask_maskOfSubset S)
    (fun m _ => maskOfSubset_subsetOfMask m)
    (fun S _ => by rw [subsetOfMask_maskOfSubset S])

private def countMaskChunk (P : Fin 64 → Bool) (offset : ℕ) : ℕ :=
  (if h : offset + 0 < 64 then (if P ⟨offset + 0, h⟩ then 1 else 0) else 0) +
  (if h : offset + 1 < 64 then (if P ⟨offset + 1, h⟩ then 1 else 0) else 0) +
  (if h : offset + 2 < 64 then (if P ⟨offset + 2, h⟩ then 1 else 0) else 0) +
  (if h : offset + 3 < 64 then (if P ⟨offset + 3, h⟩ then 1 else 0) else 0) +
  (if h : offset + 4 < 64 then (if P ⟨offset + 4, h⟩ then 1 else 0) else 0) +
  (if h : offset + 5 < 64 then (if P ⟨offset + 5, h⟩ then 1 else 0) else 0) +
  (if h : offset + 6 < 64 then (if P ⟨offset + 6, h⟩ then 1 else 0) else 0) +
  (if h : offset + 7 < 64 then (if P ⟨offset + 7, h⟩ then 1 else 0) else 0) +
  (if h : offset + 8 < 64 then (if P ⟨offset + 8, h⟩ then 1 else 0) else 0) +
  (if h : offset + 9 < 64 then (if P ⟨offset + 9, h⟩ then 1 else 0) else 0) +
  (if h : offset + 10 < 64 then (if P ⟨offset + 10, h⟩ then 1 else 0) else 0) +
  (if h : offset + 11 < 64 then (if P ⟨offset + 11, h⟩ then 1 else 0) else 0) +
  (if h : offset + 12 < 64 then (if P ⟨offset + 12, h⟩ then 1 else 0) else 0) +
  (if h : offset + 13 < 64 then (if P ⟨offset + 13, h⟩ then 1 else 0) else 0) +
  (if h : offset + 14 < 64 then (if P ⟨offset + 14, h⟩ then 1 else 0) else 0) +
  (if h : offset + 15 < 64 then (if P ⟨offset + 15, h⟩ then 1 else 0) else 0)

private lemma sum_fin64_eq_chunks (P : Fin 64 → Bool) :
    (∑ m : Fin 64, if P m then 1 else 0) =
      countMaskChunk P 0 + countMaskChunk P 16 + countMaskChunk P 32 + countMaskChunk P 48 := by
  have h16 : ∀ off : ℕ,
      (∑ i ∈ Finset.range 16, if h : off + i < 64 then (if P ⟨off + i, h⟩ then 1 else 0) else 0) =
        countMaskChunk P off := by
    intro off
    unfold countMaskChunk
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hsplit :
      (∑ k ∈ Finset.range 64, if h : k < 64 then (if P ⟨k, h⟩ then 1 else 0) else 0) =
        (∑ i ∈ Finset.range 16, if h : 0 + i < 64 then (if P ⟨0 + i, h⟩ then 1 else 0) else 0) +
        (∑ i ∈ Finset.range 16, if h : 16 + i < 64 then (if P ⟨16 + i, h⟩ then 1 else 0) else 0) +
        (∑ i ∈ Finset.range 16, if h : 32 + i < 64 then (if P ⟨32 + i, h⟩ then 1 else 0) else 0) +
        (∑ i ∈ Finset.range 16, if h : 48 + i < 64 then (if P ⟨48 + i, h⟩ then 1 else 0) else 0) := by
    rw [show (64 : ℕ) = (16 + 16) + (16 + 16) by omega,
      Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
    have h0 : (∑ i ∈ Finset.range 16, if h : i < 64 then (if P ⟨i, h⟩ then 1 else 0) else 0) =
        ∑ i ∈ Finset.range 16, if h : 0 + i < 64 then (if P ⟨0 + i, h⟩ then 1 else 0) else 0 :=
      Finset.sum_congr rfl fun _ _ => by simp only [zero_add]
    have h32 :
        (∑ i ∈ Finset.range 16, if h : (16 + 16) + i < 64 then (if P ⟨(16 + 16) + i, h⟩ then 1 else 0) else 0) =
        ∑ i ∈ Finset.range 16, if h : 32 + i < 64 then (if P ⟨32 + i, h⟩ then 1 else 0) else 0 :=
      Finset.sum_congr rfl fun _ _ => rfl
    have h48 :
        (∑ i ∈ Finset.range 16, if h : (16 + 16) + (16 + i) < 64 then (if P ⟨(16 + 16) + (16 + i), h⟩ then 1 else 0) else 0) =
        ∑ i ∈ Finset.range 16, if h : 48 + i < 64 then (if P ⟨48 + i, h⟩ then 1 else 0) else 0 :=
      Finset.sum_congr rfl fun i _ => by
        have heq : (16 + 16) + (16 + i) = 48 + i := by omega
        simp only [heq]
    rw [h0, h32, h48]
    omega
  have heq_f :
      (∑ m : Fin 64, if P m then (1 : ℕ) else 0) =
        ∑ k ∈ Finset.range 64, if h : k < 64 then (if P ⟨k, h⟩ then 1 else 0) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => if h : k < 64 then (if P ⟨k, h⟩ then 1 else 0) else 0) 64]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [dif_pos m.isLt]
  rw [heq_f, hsplit, h16 0, h16 16, h16 32, h16 48]

private lemma all_masks_chunk (P : Fin 64 → Bool)
    (h0 : countMaskChunk P 0 = 16) (h1 : countMaskChunk P 16 = 16)
    (h2 : countMaskChunk P 32 = 16) (h3 : countMaskChunk P 48 = 16) :
    ∀ m : Fin 64, P m = true := by
  have htot : (∑ m : Fin 64, if P m then 1 else 0) = 64 := by
    rw [sum_fin64_eq_chunks P, h0, h1, h2, h3]
  intro m
  by_contra hfalse
  have hPf : P m = false := by
    cases hpm : P m
    · rfl
    · exact absurd hpm hfalse
  have hle : (∑ x : Fin 64, if P x then 1 else 0) ≤
      ∑ x : Fin 64, if x = m then 0 else 1 :=
    Finset.sum_le_sum fun x _ => by
      by_cases hxm : x = m
      · rw [hxm, hPf]; simp
      · rw [if_neg hxm]; cases P x <;> decide
  have hcard : (∑ x : Fin 64, if x = m then (0 : ℕ) else 1) = 63 := by
    have hsum1 :
        (∑ x : Fin 64, (if x = m then (0 : ℕ) else 1)) +
          (∑ x : Fin 64, (if x = m then (1 : ℕ) else 0)) = ∑ _ : Fin 64, (1 : ℕ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x = m <;> simp [hx]
    have hsingle : (∑ x : Fin 64, if x = m then (1 : ℕ) else 0) = 1 := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro x _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    have h64 : (∑ _ : Fin 64, (1 : ℕ)) = 64 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  omega

private lemma k4Rep_edge_const_mask (m : Fin 64) :
    ((!subsetOfMask m 0 || (k4Rep (subsetOfMask m) 0 == k4Rep (subsetOfMask m) 1)) &&
     (!subsetOfMask m 1 || (k4Rep (subsetOfMask m) 0 == k4Rep (subsetOfMask m) 2)) &&
     (!subsetOfMask m 2 || (k4Rep (subsetOfMask m) 0 == k4Rep (subsetOfMask m) 3)) &&
     (!subsetOfMask m 3 || (k4Rep (subsetOfMask m) 1 == k4Rep (subsetOfMask m) 2)) &&
     (!subsetOfMask m 4 || (k4Rep (subsetOfMask m) 1 == k4Rep (subsetOfMask m) 3)) &&
     (!subsetOfMask m 5 || (k4Rep (subsetOfMask m) 2 == k4Rep (subsetOfMask m) 3))) = true := by
  exact all_masks_chunk _ (by decide) (by decide) (by decide) (by decide) m

private lemma k4Rep_edge_const (S : Fin 6 → Bool) (e : Fin 6) (he : S e = true) :
    k4Rep S (k4U e) = k4Rep S (k4V e) := by
  have hm := k4Rep_edge_const_mask (maskOfSubset S)
  rw [subsetOfMask_maskOfSubset S] at hm
  fin_cases e
  · have h0 : (!S 0 || (k4Rep S 0 == k4Rep S 1)) = true := by
      cases h : (!S 0 || (k4Rep S 0 == k4Rep S 1))
      · rw [h] at hm; simp at hm
      · rfl
    rw [he] at h0; simpa [k4U, k4V, fin4_beq_iff] using h0
  · have h1 : (!S 1 || (k4Rep S 0 == k4Rep S 2)) = true := by
      cases h : (!S 1 || (k4Rep S 0 == k4Rep S 2))
      · rw [h] at hm; simp at hm
      · rfl
    rw [he] at h1; simpa [k4U, k4V, fin4_beq_iff] using h1
  · have h2 : (!S 2 || (k4Rep S 0 == k4Rep S 3)) = true := by
      cases h : (!S 2 || (k4Rep S 0 == k4Rep S 3))
      · rw [h] at hm; simp at hm
      · rfl
    rw [he] at h2; simpa [k4U, k4V, fin4_beq_iff] using h2
  · have h3 : (!S 3 || (k4Rep S 1 == k4Rep S 2)) = true := by
      cases h : (!S 3 || (k4Rep S 1 == k4Rep S 2))
      · rw [h] at hm; simp at hm
      · rfl
    rw [he] at h3; simpa [k4U, k4V, fin4_beq_iff] using h3
  · have h4 : (!S 4 || (k4Rep S 1 == k4Rep S 3)) = true := by
      cases h : (!S 4 || (k4Rep S 1 == k4Rep S 3))
      · rw [h] at hm; simp at hm
      · rfl
    rw [he] at h4; simpa [k4U, k4V, fin4_beq_iff] using h4
  · have h5 : (!S 5 || (k4Rep S 2 == k4Rep S 3)) = true := by
      cases h : (!S 5 || (k4Rep S 2 == k4Rep S 3))
      · rw [h] at hm; simp at hm
      · rfl
    rw [he] at h5; simpa [k4U, k4V, fin4_beq_iff] using h5

private lemma k4Relax_preserves_const (S : Fin 6 → Bool) (q r : Fin 4 → Fin 4)
    (hadj : ∀ u v : Fin 4, k4Adj S u v = true → q u = q v)
    (hr : ∀ u : Fin 4, q (r u) = q u) :
    ∀ u : Fin 4, q (k4Relax S r u) = q u := by
  intro u
  unfold k4Relax
  dsimp only
  have hstep : ∀ (a : Fin 4) (m : Fin 4), q m = q u →
      q (if k4Adj S u a && (r a).val < m.val then r a else m) = q u := by
    intro a m hm
    by_cases hc : (k4Adj S u a && (r a).val < m.val) = true
    · rw [if_pos hc]
      have ha : k4Adj S u a = true := by
        cases h : k4Adj S u a
        · rw [h] at hc; cases hc
        · rfl
      rw [hr a, hadj u a ha]
    · rw [if_neg hc, hm]
  exact hstep 3 _ (hstep 2 _ (hstep 1 _ (hstep 0 _ (hr u))))

private lemma subsetKeyEq_iff_ker (S : Fin 6 → Bool) (p q : Fin 4 → Fin 4) :
    subsetKeyEq S p q = true ↔
      ∀ e : Fin 6, S e = true → z4Sub (p (k4U e)) (q (k4U e)) = z4Sub (p (k4V e)) (q (k4V e)) := by
  constructor
  · intro h e hSe
    unfold subsetKeyEq at h
    fin_cases e
    · have h0 : (!S 0 || edgeZ4 p 0 1 == edgeZ4 q 0 1) = true := by
        cases hx : (!S 0 || edgeZ4 p 0 1 == edgeZ4 q 0 1)
        · rw [hx] at h; simp at h
        · rfl
      rw [hSe] at h0
      exact (z4Sub_eq_iff_edge_eq (p 0) (p 1) (q 0) (q 1)).mp ((fin4_beq_iff _ _).mp (by simpa using h0))
    · have h1 : (!S 1 || edgeZ4 p 0 2 == edgeZ4 q 0 2) = true := by
        cases hx : (!S 1 || edgeZ4 p 0 2 == edgeZ4 q 0 2)
        · rw [hx] at h; simp at h
        · rfl
      rw [hSe] at h1
      exact (z4Sub_eq_iff_edge_eq (p 0) (p 2) (q 0) (q 2)).mp ((fin4_beq_iff _ _).mp (by simpa using h1))
    · have h2 : (!S 2 || edgeZ4 p 0 3 == edgeZ4 q 0 3) = true := by
        cases hx : (!S 2 || edgeZ4 p 0 3 == edgeZ4 q 0 3)
        · rw [hx] at h; simp at h
        · rfl
      rw [hSe] at h2
      exact (z4Sub_eq_iff_edge_eq (p 0) (p 3) (q 0) (q 3)).mp ((fin4_beq_iff _ _).mp (by simpa using h2))
    · have h3 : (!S 3 || edgeZ4 p 1 2 == edgeZ4 q 1 2) = true := by
        cases hx : (!S 3 || edgeZ4 p 1 2 == edgeZ4 q 1 2)
        · rw [hx] at h; simp at h
        · rfl
      rw [hSe] at h3
      exact (z4Sub_eq_iff_edge_eq (p 1) (p 2) (q 1) (q 2)).mp ((fin4_beq_iff _ _).mp (by simpa using h3))
    · have h4 : (!S 4 || edgeZ4 p 1 3 == edgeZ4 q 1 3) = true := by
        cases hx : (!S 4 || edgeZ4 p 1 3 == edgeZ4 q 1 3)
        · rw [hx] at h; simp at h
        · rfl
      rw [hSe] at h4
      exact (z4Sub_eq_iff_edge_eq (p 1) (p 3) (q 1) (q 3)).mp ((fin4_beq_iff _ _).mp (by simpa using h4))
    · have h5 : (!S 5 || edgeZ4 p 2 3 == edgeZ4 q 2 3) = true := by
        cases hx : (!S 5 || edgeZ4 p 2 3 == edgeZ4 q 2 3)
        · rw [hx] at h; simp at h
        · rfl
      rw [hSe] at h5
      exact (z4Sub_eq_iff_edge_eq (p 2) (p 3) (q 2) (q 3)).mp ((fin4_beq_iff _ _).mp (by simpa using h5))
  · intro hall
    unfold subsetKeyEq
    have hbit : ∀ e : Fin 6, (!S e || edgeZ4 p (k4U e) (k4V e) == edgeZ4 q (k4U e) (k4V e)) = true := by
      intro e
      cases hSe : S e
      · rfl
      · simp only [Bool.not_true, Bool.false_or, fin4_beq_iff]
        exact (z4Sub_eq_iff_edge_eq (p (k4U e)) (p (k4V e)) (q (k4U e)) (q (k4V e))).mpr (hall e hSe)
    rw [hbit 0, hbit 1, hbit 2, hbit 3, hbit 4, hbit 5]
    rfl

private lemma ker_const_on_rep (S : Fin 6 → Bool) (z : Fin 4 → Fin 4)
    (hz : subsetKeyEq S z (fun _ => 0) = true) :
    ∀ u : Fin 4, z (k4Rep S u) = z u := by
  have he := (subsetKeyEq_iff_ker S z (fun _ => 0)).mp hz
  have hedge : ∀ e : Fin 6, S e = true → z (k4U e) = z (k4V e) := by
    intro e hSe
    have h := he e hSe
    have hz0 : ∀ a : Fin 4, z4Sub a 0 = a := fun a => by fin_cases a <;> decide
    rwa [hz0, hz0] at h
  have hadj : ∀ u v : Fin 4, k4Adj S u v = true → z u = z v := by
    intro u v huv
    unfold k4Adj at huv
    fin_cases u <;> fin_cases v
    all_goals first
      | rfl
      | (simp only [Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.and_false,
          Bool.and_true, Bool.or_true, Bool.true_or, fin4_beq_iff] at huv;
          first
          | exact absurd huv Bool.false_ne_true
          | exact hedge 0 huv | exact (hedge 0 huv).symm
          | exact hedge 1 huv | exact (hedge 1 huv).symm
          | exact hedge 2 huv | exact (hedge 2 huv).symm
          | exact hedge 3 huv | exact (hedge 3 huv).symm
          | exact hedge 4 huv | exact (hedge 4 huv).symm
          | exact hedge 5 huv | exact (hedge 5 huv).symm)
  have h0 : ∀ u : Fin 4, z u = z u := fun _ => rfl
  have h1 := k4Relax_preserves_const S z (fun x => x) hadj h0
  have h2 := k4Relax_preserves_const S z _ hadj h1
  exact k4Relax_preserves_const S z _ hadj h2

private lemma targetSum_eq_sum_compSum (S : Fin 6 → Bool) (z : Fin 4 → Fin 4)
    (hz : subsetKeyEq S z (fun _ => 0) = true) :
    targetSum z 0 1 2 3 0 =
      z4Add
        (z4Add (z4Mul (z 0) (k4CompSum S 0)) (z4Mul (z 1) (k4CompSum S 1)))
        (z4Add (z4Mul (z 2) (k4CompSum S 2)) (z4Mul (z 3) (k4CompSum S 3))) := by
  have hrep := ker_const_on_rep S z hz
  have hdist : ∀ (v : Fin 4) (r : Fin 4),
      z4Mul v (k4CompSum S r) =
        z4Add (z4Add (if k4Rep S 0 == r then z4Mul v 3 else 0)
                     (if k4Rep S 1 == r then z4Mul v 1 else 0))
              (z4Add (if k4Rep S 2 == r then z4Mul v 3 else 0)
                     (if k4Rep S 3 == r then z4Mul v 1 else 0)) := by
    intro v r
    unfold k4CompSum comp1Weight
    rw [← z4Mul_add_distrib, ← z4Mul_add_distrib, ← z4Mul_add_distrib]
    have hite : ∀ (b : Bool) (c : Fin 4), z4Mul v (if b then c else 0) = if b then z4Mul v c else 0 :=
      fun b c => by cases b <;> simp [z4Mul_zero]
    simp only [hite]
  have hpick : ∀ (x : Fin 4) (c : Fin 4),
      z4Add (z4Add (if k4Rep S x == 0 then z4Mul (z 0) c else 0)
                   (if k4Rep S x == 1 then z4Mul (z 1) c else 0))
            (z4Add (if k4Rep S x == 2 then z4Mul (z 2) c else 0)
                   (if k4Rep S x == 3 then z4Mul (z 3) c else 0)) =
      z4Mul (z x) c := by
    intro x c
    have hx := hrep x
    cases hr : k4Rep S x using Fin.cases with
    | zero =>
        rw [hr] at hx; rw [← hx]
        have b0 : ((0 : Fin 4) == 0) = true := by decide
        have b1 : ((0 : Fin 4) == 1) = false := by decide
        have b2 : ((0 : Fin 4) == 2) = false := by decide
        have b3 : ((0 : Fin 4) == 3) = false := by decide
        simp only [b0, b1, b2, b3, ↓reduceIte, Bool.false_eq_true, z4Add_zero]
    | succ i =>
        fin_cases i
        · have h1 : k4Rep S x = 1 := hr
          rw [h1] at hx; rw [← hx]
          have b0 : ((1 : Fin 4) == 0) = false := by decide
          have b1 : ((1 : Fin 4) == 1) = true := by decide
          have b2 : ((1 : Fin 4) == 2) = false := by decide
          have b3 : ((1 : Fin 4) == 3) = false := by decide
          simp only [b0, b1, b2, b3, ↓reduceIte, Bool.false_eq_true, z4Add_zero, z4Zero_add]
        · have h2 : k4Rep S x = 2 := hr
          rw [h2] at hx; rw [← hx]
          have b0 : ((2 : Fin 4) == 0) = false := by decide
          have b1 : ((2 : Fin 4) == 1) = false := by decide
          have b2 : ((2 : Fin 4) == 2) = true := by decide
          have b3 : ((2 : Fin 4) == 3) = false := by decide
          simp only [b0, b1, b2, b3, ↓reduceIte, Bool.false_eq_true, z4Add_zero, z4Zero_add]
        · have h3 : k4Rep S x = 3 := hr
          rw [h3] at hx; rw [← hx]
          have b0 : ((3 : Fin 4) == 0) = false := by decide
          have b1 : ((3 : Fin 4) == 1) = false := by decide
          have b2 : ((3 : Fin 4) == 2) = false := by decide
          have b3 : ((3 : Fin 4) == 3) = true := by decide
          simp only [b0, b1, b2, b3, ↓reduceIte, Bool.false_eq_true, z4Add_zero, z4Zero_add]
  have hrearr : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 : Fin 4),
      z4Add (z4Add (z4Add (z4Add a0 b0) (z4Add c0 d0)) (z4Add (z4Add a1 b1) (z4Add c1 d1)))
            (z4Add (z4Add (z4Add a2 b2) (z4Add c2 d2)) (z4Add (z4Add a3 b3) (z4Add c3 d3))) =
      z4Add (z4Add (z4Add (z4Add a0 a1) (z4Add a2 a3)) (z4Add (z4Add b0 b1) (z4Add b2 b3)))
            (z4Add (z4Add (z4Add c0 c1) (z4Add c2 c3)) (z4Add (z4Add d0 d1) (z4Add d2 d3))) := by
    intro a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3
    rw [z4Add_swap4 (z4Add a0 b0) (z4Add c0 d0) (z4Add a1 b1) (z4Add c1 d1),
        z4Add_swap4 (z4Add a2 b2) (z4Add c2 d2) (z4Add a3 b3) (z4Add c3 d3),
        z4Add_swap4 (z4Add (z4Add a0 b0) (z4Add a1 b1)) (z4Add (z4Add c0 d0) (z4Add c1 d1))
                    (z4Add (z4Add a2 b2) (z4Add a3 b3)) (z4Add (z4Add c2 d2) (z4Add c3 d3)),
        z4Add_swap4 a0 b0 a1 b1, z4Add_swap4 c0 d0 c1 d1,
        z4Add_swap4 a2 b2 a3 b3, z4Add_swap4 c2 d2 c3 d3,
        z4Add_swap4 (z4Add a0 a1) (z4Add b0 b1) (z4Add a2 a3) (z4Add b2 b3),
        z4Add_swap4 (z4Add c0 c1) (z4Add d0 d1) (z4Add c2 c3) (z4Add d2 d3)]
  rw [hdist (z 0) 0, hdist (z 1) 1, hdist (z 2) 2, hdist (z 3) 3, hrearr,
    hpick 0 3, hpick 1 1, hpick 2 3, hpick 3 1]
  unfold targetSum edgeZ4
  have hz_eq : ∀ u0 u1 u2 u3 : Fin 4,
      z4Add (z4Add (z4Sub u1 u0) (z4Sub u3 u2)) 0 =
        z4Add (z4Add (z4Mul u0 3) (z4Mul u1 1)) (z4Add (z4Mul u2 3) (z4Mul u3 1)) := by
    intro u0 u1 u2 u3
    fin_cases u0 <;> fin_cases u1 <;> fin_cases u2 <;> fin_cases u3 <;> decide
  exact hz_eq (z 0) (z 1) (z 2) (z 3)

private lemma targetSum_shift_add (p q : Fin 4 → Fin 4) (d : Fin 4) :
    targetSum (fun i => z4Add (p i) (q i)) 0 1 2 3 d =
      z4Add (targetSum p 0 1 2 3 d) (targetSum q 0 1 2 3 0) := by
  unfold targetSum edgeZ4
  have h : ∀ p0 p1 p2 p3 q0 q1 q2 q3 d0 : Fin 4,
      z4Add (z4Add (z4Sub (z4Add p1 q1) (z4Add p0 q0)) (z4Sub (z4Add p3 q3) (z4Add p2 q2))) d0 =
      z4Add (z4Add (z4Add (z4Sub p1 p0) (z4Sub p3 p2)) d0)
            (z4Add (z4Add (z4Sub q1 q0) (z4Sub q3 q2)) 0) := by
    intro p0 p1 p2 p3 q0 q1 q2 q3 d0
    have hs1 : z4Sub (z4Add p1 q1) (z4Add p0 q0) = z4Add (z4Sub p1 p0) (z4Sub q1 q0) := by
      rw [z4Add_eq_z4Add_sub]
    have hs2 : z4Sub (z4Add p3 q3) (z4Add p2 q2) = z4Add (z4Sub p3 p2) (z4Sub q3 q2) := by
      rw [z4Add_eq_z4Add_sub]
    rw [hs1, hs2, z4Add_zero]
    rw [z4Add_assoc (z4Sub p1 p0) (z4Sub q1 q0),
      ← z4Add_assoc (z4Sub q1 q0) (z4Sub p3 p2),
      z4Add_comm (z4Sub q1 q0) (z4Sub p3 p2),
      z4Add_assoc (z4Sub p3 p2) (z4Sub q1 q0),
      ← z4Add_assoc (z4Sub p1 p0) (z4Sub p3 p2),
      z4Add_assoc (z4Add (z4Sub p1 p0) (z4Sub p3 p2)) _ d0,
      z4Add_comm (z4Add (z4Sub q1 q0) (z4Sub q3 q2)) d0,
      ← z4Add_assoc]
  exact h (p 0) (p 1) (p 2) (p 3) (q 0) (q 1) (q 2) (q 3) d

private lemma subsetKeyEq_add_shift (S : Fin 6 → Bool) (p q z : Fin 4 → Fin 4) :
    subsetKeyEq S (fun i => z4Add (p i) (z i)) (fun i => z4Add (q i) (z i)) =
      subsetKeyEq S p q := by
  have he : ∀ u v : Fin 4,
      edgeZ4 (fun i => z4Add (p i) (z i)) u v = edgeZ4 (fun i => z4Add (q i) (z i)) u v ↔
        edgeZ4 p u v = edgeZ4 q u v := by
    intro u v
    unfold edgeZ4
    have hshift : ∀ a b c : Fin 4, z4Sub (z4Add a c) (z4Add b c) = z4Sub a b := by
      intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    rw [hshift, hshift]
  have hbit : ∀ u v : Fin 4,
      (edgeZ4 (fun i => z4Add (p i) (z i)) u v == edgeZ4 (fun i => z4Add (q i) (z i)) u v) =
        (edgeZ4 p u v == edgeZ4 q u v) := by
    intro u v
    by_cases h : edgeZ4 p u v = edgeZ4 q u v
    · rw [fin4_beq_eq_true ((he u v).mpr h), fin4_beq_eq_true h]
    · rw [fin4_beq_eq_false (fun h' => h ((he u v).mp h')), fin4_beq_eq_false h]
  unfold subsetKeyEq
  rw [hbit 0 1, hbit 0 2, hbit 0 3, hbit 1 2, hbit 1 3, hbit 2 3]

private lemma subsetKeyEq_ker_add (S : Fin 6 → Bool) (p q : Fin 4 → Fin 4)
    (hq : subsetKeyEq S q (fun _ => 0) = true) (m : Fin 4) :
    subsetKeyEq S (fun i => z4Add (p i) (z4Mul m (q i))) p = true := by
  rw [subsetKeyEq_iff_ker]
  intro e hSe
  have hq' := (subsetKeyEq_iff_ker S q (fun _ => 0)).mp hq e hSe
  have hz0 : ∀ a : Fin 4, z4Sub a 0 = a := fun a => by fin_cases a <;> decide
  rw [hz0, hz0] at hq'
  have hs : ∀ a b : Fin 4, z4Sub (z4Add a b) a = b := fun a b => by
    rw [z4Add_comm, z4Add_sub_cancel]
  rw [hs, hs, hq']

private lemma exists_ker_shift_of_compSum (S : Fin 6 → Bool) (r : Fin 4) :
    let q : Fin 4 → Fin 4 := fun x => if k4Rep S x == r then 1 else 0
    subsetKeyEq S q (fun _ => 0) = true ∧ targetSum q 0 1 2 3 0 = k4CompSum S r := by
  dsimp only
  let q : Fin 4 → Fin 4 := fun x => if k4Rep S x == r then 1 else 0
  have hker : subsetKeyEq S q (fun _ => 0) = true := by
    rw [subsetKeyEq_iff_ker]
    intro e hSe
    have hz0 : ∀ a : Fin 4, z4Sub a 0 = a := fun a => by fin_cases a <;> decide
    rw [hz0, hz0]
    dsimp only [q]
    rw [k4Rep_edge_const S e hSe]
  refine ⟨hker, ?_⟩
  unfold targetSum edgeZ4 k4CompSum comp1Weight
  dsimp only [q]
  cases (k4Rep S 0 == r) <;> cases (k4Rep S 1 == r) <;>
    cases (k4Rep S 2 == r) <;> cases (k4Rep S 3 == r) <;> decide

private lemma targetSum_mul (m : Fin 4) (q : Fin 4 → Fin 4) :
    targetSum (fun i => z4Mul m (q i)) 0 1 2 3 0 = z4Mul m (targetSum q 0 1 2 3 0) := by
  unfold targetSum edgeZ4
  rw [z4Mul_sub_distrib, z4Mul_sub_distrib, z4Mul_add_distrib, z4Add_zero, z4Add_zero]

private lemma countStates4_ker_pos (S : Fin 6 → Bool) (p : Fin 4 → Fin 4) :
    0 < countStates4 (fun q => subsetKeyEq S q p) := by
  rw [countStates4_eq_sum]
  have hself : subsetKeyEq S p p = true := by
    unfold subsetKeyEq
    simp only [fin4_beq_self, Bool.or_true, Bool.and_self]
  have hle : (if subsetKeyEq S p p then (1 : ℕ) else 0) ≤
      ∑ q : Fin 4 → Fin 4, if subsetKeyEq S q p then 1 else 0 :=
    Finset.single_le_sum (fun q _ => Nat.zero_le _) (Finset.mem_univ p)
  rw [hself] at hle
  omega

private lemma subsetKeyEq_symm (S : Fin 6 → Bool) (p q : Fin 4 → Fin 4) :
    subsetKeyEq S p q = subsetKeyEq S q p := by
  have hb : ∀ a b : Fin 4, (a == b) = (b == a) := fun a b => by
    fin_cases a <;> fin_cases b <;> decide
  unfold subsetKeyEq
  rw [hb (edgeZ4 p 0 1), hb (edgeZ4 p 0 2), hb (edgeZ4 p 0 3),
    hb (edgeZ4 p 1 2), hb (edgeZ4 p 1 3), hb (edgeZ4 p 2 3)]

private lemma avg_over_coset (S : Fin 6 → Bool) (g : (Fin 4 → Fin 4) → ℝ) :
    (∑ p : Fin 4 → Fin 4,
      (∑ q : Fin 4 → Fin 4,
        if subsetKeyEq S q p then g q else 0) /
          (countStates4 (fun q => subsetKeyEq S q p) : ℝ)) =
    ∑ q : Fin 4 → Fin 4, g q := by
  have hk_eq : ∀ p q : Fin 4 → Fin 4, subsetKeyEq S q p = true →
      countStates4 (fun r => subsetKeyEq S r p) = countStates4 (fun r => subsetKeyEq S r q) := by
    intro p q hqp
    rw [countStates4_eq_sum, countStates4_eq_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have heq_b : subsetKeyEq S r p = subsetKeyEq S r q := by
      by_cases h1 : subsetKeyEq S r p = true
      · have h2 : subsetKeyEq S r q = true := by
          rw [subsetKeyEq_iff_ker] at h1 hqp ⊢
          intro e hSe
          rw [← z4Sub_sub_cancel_mid (r (k4U e)) (p (k4U e)) (q (k4U e)),
              h1 e hSe, hqp e hSe, z4Sub_sub_cancel_mid]
        rw [h1, h2]
      · have hf1 : subsetKeyEq S r p = false := by
          cases hx : subsetKeyEq S r p
          · rfl
          · exact absurd hx h1
        have hf2 : subsetKeyEq S r q = false := by
          cases hx : subsetKeyEq S r q
          · rfl
          · exfalso
            rw [subsetKeyEq_iff_ker] at hx hqp
            have h1' : subsetKeyEq S r p = true := by
              rw [subsetKeyEq_iff_ker]
              intro e hSe
              rw [← z4Sub_telescope_3 (r (k4U e)) (q (k4U e)) (p (k4U e)),
                  hx e hSe, hqp e hSe, z4Sub_telescope_3]
            exact h1 h1'
        rw [hf1, hf2]
    rw [heq_b]
  have hrew :
      (∑ p : Fin 4 → Fin 4,
        (∑ q : Fin 4 → Fin 4, if subsetKeyEq S q p then g q else 0) /
          (countStates4 (fun r => subsetKeyEq S r p) : ℝ)) =
      ∑ p : Fin 4 → Fin 4, ∑ q : Fin 4 → Fin 4,
        if subsetKeyEq S q p then g q / (countStates4 (fun r => subsetKeyEq S r q) : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hqp : subsetKeyEq S q p = true
    · rw [if_pos hqp, if_pos hqp, hk_eq p q hqp]
    · have hf : subsetKeyEq S q p = false := by
        cases hx : subsetKeyEq S q p
        · rfl
        · exact absurd hx hqp
      rw [hf]
      simp
  rw [hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hsum_q :
      (∑ p : Fin 4 → Fin 4,
        if subsetKeyEq S q p then g q / (countStates4 (fun r => subsetKeyEq S r q) : ℝ) else 0) =
      (countStates4 (fun p => subsetKeyEq S p q) : ℝ) *
        (g q / (countStates4 (fun r => subsetKeyEq S r q) : ℝ)) := by
    have hs : ∀ p : Fin 4 → Fin 4, subsetKeyEq S q p = subsetKeyEq S p q :=
      fun p => subsetKeyEq_symm S q p
    simp_rw [hs]
    rw [countStates4_eq_sum]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    exact congrArg (fun n : ℕ => (n : ℝ)) (Finset.card_filter _ _)
  rw [hsum_q]
  have hpos : (countStates4 (fun r => subsetKeyEq S r q) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (countStates4_ker_pos S q).ne'
  field_simp [hpos]

private lemma sum_states4_eq_sum_fn (f : (Fin 4 → Fin 4) → ℝ) :
    (∑ p0 : Fin 4, ∑ p1 : Fin 4, ∑ p2 : Fin 4, ∑ p3 : Fin 4, f (mkState4 p0 p1 p2 p3)) =
      ∑ p : Fin 4 → Fin 4, f p := by
  symm
  let e : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → (Fin 4 → Fin 4) :=
    fun t => mkState4 t.1 t.2.1 t.2.2.1 t.2.2.2
  let inv : (Fin 4 → Fin 4) → (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
    fun p => (p 0, p 1, p 2, p 3)
  have hbij : (∑ p : Fin 4 → Fin 4, f p) =
      ∑ t : Fin 4 × Fin 4 × Fin 4 × Fin 4, f (e t) :=
    Finset.sum_bij' (fun p _ => inv p) (fun t _ => e t)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun p _ => mkState4_eta p)
      (fun t _ => by rcases t with ⟨a, b, c, d⟩; rfl)
      (fun p _ => by dsimp only [e, inv]; rw [mkState4_eta p])
  rw [hbij, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rfl

private lemma comp1_mask_counts :
    (∑ S : Fin 6 → Bool, if isZeroBitSubset S then 1 else 0) = 23 ∧
    (∑ S : Fin 6 → Bool, if isOneBitSubset S then 1 else 0) = 1 ∧
    (∑ S : Fin 6 → Bool, if isTwoBitSubset S then 1 else 0) = 40 ∧
    (∀ S : Fin 6 → Bool, isOneBitSubset S = true → maskOfSubset S = ⟨18, by decide⟩) := by
  have hz : (∑ S : Fin 6 → Bool, if isZeroBitSubset S then 1 else 0) = 23 := by
    rw [sum_subsets_eq_sum_mask, sum_fin64_eq_chunks]
    have h0 : countMaskChunk (fun m => isZeroBitSubset (subsetOfMask m)) 0 = 11 := by decide
    have h1 : countMaskChunk (fun m => isZeroBitSubset (subsetOfMask m)) 16 = 5 := by decide
    have h2 : countMaskChunk (fun m => isZeroBitSubset (subsetOfMask m)) 32 = 5 := by decide
    have h3 : countMaskChunk (fun m => isZeroBitSubset (subsetOfMask m)) 48 = 2 := by decide
    rw [h0, h1, h2, h3]
  have ho : (∑ S : Fin 6 → Bool, if isOneBitSubset S then 1 else 0) = 1 := by
    rw [sum_subsets_eq_sum_mask, sum_fin64_eq_chunks]
    have h0 : countMaskChunk (fun m => isOneBitSubset (subsetOfMask m)) 0 = 0 := by decide
    have h1 : countMaskChunk (fun m => isOneBitSubset (subsetOfMask m)) 16 = 1 := by decide
    have h2 : countMaskChunk (fun m => isOneBitSubset (subsetOfMask m)) 32 = 0 := by decide
    have h3 : countMaskChunk (fun m => isOneBitSubset (subsetOfMask m)) 48 = 0 := by decide
    rw [h0, h1, h2, h3]
  have ht : (∑ S : Fin 6 → Bool, if isTwoBitSubset S then 1 else 0) = 40 := by
    rw [sum_subsets_eq_sum_mask, sum_fin64_eq_chunks]
    have h0 : countMaskChunk (fun m => isTwoBitSubset (subsetOfMask m)) 0 = 5 := by decide
    have h1 : countMaskChunk (fun m => isTwoBitSubset (subsetOfMask m)) 16 = 10 := by decide
    have h2 : countMaskChunk (fun m => isTwoBitSubset (subsetOfMask m)) 32 = 11 := by decide
    have h3 : countMaskChunk (fun m => isTwoBitSubset (subsetOfMask m)) 48 = 14 := by decide
    rw [h0, h1, h2, h3]
  have huniq : ∀ S : Fin 6 → Bool, isOneBitSubset S = true → maskOfSubset S = ⟨18, by decide⟩ := by
    intro S hS
    have hall : ∀ m : Fin 64,
        (!isOneBitSubset (subsetOfMask m) || (m == ⟨18, by decide⟩)) = true :=
      all_masks_chunk _ (by decide) (by decide) (by decide) (by decide)
    have hm := hall (maskOfSubset S)
    rw [subsetOfMask_maskOfSubset S, hS] at hm
    simp only [Bool.not_true, Bool.false_or] at hm
    have hval : (maskOfSubset S).val = 18 := by
      have hbeq : ((maskOfSubset S).val == 18) = true := hm
      exact eq_of_beq hbeq
    exact Fin.ext hval
  exact ⟨hz, ho, ht, huniq⟩

private lemma fiber_shift_bij (S : Fin 6 → Bool) (p q0 : Fin 4 → Fin 4) (d t t' : Fin 4)
    (hq0 : subsetKeyEq S q0 (fun _ => 0) = true) :
    countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) =
      countStates4 (fun q => subsetKeyEq S q p &&
        targetSum q 0 1 2 3 d == z4Add t (targetSum q0 0 1 2 3 0)) := by
  let s := targetSum q0 0 1 2 3 0
  let f : (Fin 4 → Fin 4) → (Fin 4 → Fin 4) := fun q i => z4Add (q i) (q0 i)
  let g : (Fin 4 → Fin 4) → (Fin 4 → Fin 4) := fun q i => z4Sub (q i) (q0 i)
  refine countStates4_bij _ _ f g
    (fun q => by funext i; exact z4Sub_add_cancel (q i) (q0 i))
    (fun q => by funext i; exact z4Add_sub_cancel (q i) (q0 i))
    (fun q => ?_)
  have hk_eq : subsetKeyEq S (f q) p = subsetKeyEq S q p := by
    have h1 : subsetKeyEq S (f q) (fun i => z4Add (p i) (q0 i)) = subsetKeyEq S q p :=
      subsetKeyEq_add_shift S q p q0
    have h2 : subsetKeyEq S (fun i => z4Add (p i) (q0 i)) p = true := by
      have h := subsetKeyEq_ker_add S p q0 hq0 1
      simpa only [z4_one_mul] using h
    rw [← h1]
    by_cases hfp : subsetKeyEq S (f q) p = true
    · have hboth : subsetKeyEq S (f q) (fun i => z4Add (p i) (q0 i)) = true := by
        rw [subsetKeyEq_iff_ker] at hfp h2 ⊢
        intro e hSe
        rw [← z4Sub_sub_cancel_mid (f q (k4U e)) (p (k4U e)) (z4Add (p (k4U e)) (q0 (k4U e))),
            hfp e hSe, h2 e hSe, z4Sub_sub_cancel_mid]
      rw [hfp, hboth]
    · have hfp_f : subsetKeyEq S (f q) p = false := by
        cases hx : subsetKeyEq S (f q) p
        · rfl
        · exact absurd hx hfp
      have hother_f : subsetKeyEq S (f q) (fun i => z4Add (p i) (q0 i)) = false := by
        cases hx : subsetKeyEq S (f q) (fun i => z4Add (p i) (q0 i))
        · rfl
        · exfalso
          rw [subsetKeyEq_iff_ker] at hx h2
          have ht : subsetKeyEq S (f q) p = true := by
            rw [subsetKeyEq_iff_ker]
            intro e hSe
            rw [← z4Sub_telescope_3 (f q (k4U e)) (z4Add (p (k4U e)) (q0 (k4U e))) (p (k4U e)),
                hx e hSe, h2 e hSe, z4Sub_telescope_3]
          exact hfp ht
      rw [hfp_f, hother_f]
  have ht_eq : (targetSum q 0 1 2 3 d == t) = (targetSum (f q) 0 1 2 3 d == z4Add t s) := by
    rw [show targetSum (f q) 0 1 2 3 d = z4Add (targetSum q 0 1 2 3 d) s from targetSum_shift_add q q0 d]
    have hb : ∀ a t0 s0 : Fin 4, (a == t0) = (z4Add a s0 == z4Add t0 s0) := fun a t0 s0 => by
      fin_cases a <;> fin_cases t0 <;> fin_cases s0 <;> decide
    exact hb _ t s
  rw [hk_eq, ht_eq]

private lemma fiber_sum_eq_ksz (S : Fin 6 → Bool) (p : Fin 4 → Fin 4) (d : Fin 4) :
    (∑ t : Fin 4, countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t)) =
      countStates4 (fun q => subsetKeyEq S q p) := by
  simp_rw [countStates4_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single (targetSum q 0 1 2 3 d)]
  · rw [fin4_beq_self, Bool.and_true]
  · intro t _ hne
    rw [fin4_beq_eq_false (Ne.symm hne), Bool.and_false]
    rfl
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma card_states4 : (Fintype.card (Fin 4 → Fin 4) : ℝ) = 256 := by
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  norm_num

/-- **Theorem 4 (`b2_ksubset_component_homomorphism`)**:
Exact additive-subgroup homomorphism theorem across all `2^6 = 64` undirected edge subsets
of `K₄(ℤ₄)` for `comp1` (`r = k(0→1) + k(2→3) + d`):
1. Exact partition `23` zero-bit (`MI = 0`, `Bayes = 1/4`), `1` one-bit (`MI = ln 2`,
   `Bayes = 1/2`), and `40` two-bit (`MI = 2 ln 2`, exact deterministic determination) subsets;
2. The unique 1-bit subset is `M₃ = {(0,2), (1,3)}` (mask `18`);
3. Exact 2-bit non-queried rewiring shortcuts:
   - `M₂ = {(0,3), (2,1)}` (mask `12`) satisfies `k(0→3) + k(2→1) + d = k(0→1) + k(2→3) + d`
     for all `p, d`, deterministically fixing `s = k(0→1) + k(2→3) mod 4`;
   - Orientation-matched `M₂' = {(0,2), (3,1)}` satisfies `k(0→2) + k(3→1) + d = k(0→1) + k(3→2) + d`;
   - Generally, for all `u, v, w, z : Fin 4`, `k(u→z) + k(w→v) = k(u→v) + k(w→z)`;
4. Complete trichotomy for every `S : Fin 6 → Bool` and `d : Fin 4`. -/
theorem b2_ksubset_component_homomorphism :
    ((∑ S : Fin 6 → Bool, if isZeroBitSubset S then 1 else 0) = 23 ∧
      (∑ S : Fin 6 → Bool, if isOneBitSubset S then 1 else 0) = 1 ∧
      (∑ S : Fin 6 → Bool, if isTwoBitSubset S then 1 else 0) = 40 ∧
      (23 : ℕ) + 1 + 40 = 64) ∧
    (∀ S : Fin 6 → Bool, isOneBitSubset S = true → maskOfSubset S = ⟨18, by decide⟩) ∧
    (∀ (p : Fin 4 → Fin 4) (d : Fin 4),
      z4Add (z4Add (edgeZ4 p 0 3) (edgeZ4 p 2 1)) d = targetSum p 0 1 2 3 d ∧
      z4Add (z4Add (edgeZ4 p 0 2) (edgeZ4 p 3 1)) d = targetSum p 0 1 3 2 d ∧
      ∀ (u v w z : Fin 4),
        z4Add (edgeZ4 p u z) (edgeZ4 p w v) = z4Add (edgeZ4 p u v) (edgeZ4 p w z)) ∧
    (∀ (S : Fin 6 → Bool) (d : Fin 4),
      (isZeroBitSubset S = true →
        subsetMI4 S d = 0 ∧
        ∀ f : (Fin 6 → Fin 4) → Fin 4,
          (countStates4 (fun p => targetSum p 0 1 2 3 d == f (subsetKey S p)) : ℝ) / 256 = 1 / 4) ∧
      (isOneBitSubset S = true →
        subsetMI4 S d = Real.log 2 ∧
        ∀ f : (Fin 6 → Fin 4) → Fin 4,
          (countStates4 (fun p => targetSum p 0 1 2 3 d == f (subsetKey S p)) : ℝ) / 256 ≤ 1 / 2) ∧
      (isTwoBitSubset S = true →
        subsetMI4 S d = 2 * Real.log 2 ∧
        ∃ f : (Fin 6 → Fin 4) → Fin 4,
          ∀ p : Fin 4 → Fin 4, targetSum p 0 1 2 3 d = f (subsetKey S p))) := by
  have hkey_eq_of_subsetKeyEq : ∀ (S : Fin 6 → Bool) (p q : Fin 4 → Fin 4),
      subsetKeyEq S q p = true → subsetKey S q = subsetKey S p := by
    intro S p q hqp
    funext e
    unfold subsetKey
    cases hSe : S e
    · rfl
    · simp only [↓reduceIte]
      have h := (subsetKeyEq_iff_ker S q p).mp hqp e hSe
      exact (z4Sub_eq_iff_edge_eq (q (k4U e)) (q (k4V e)) (p (k4U e)) (p (k4V e))).mpr h
  refine ⟨⟨comp1_mask_counts.1, comp1_mask_counts.2.1, comp1_mask_counts.2.2.1, by norm_num⟩,
    comp1_mask_counts.2.2.2, ?_, ?_⟩
  · intro p d
    have hrew : ∀ u v w z : Fin 4,
        z4Add (edgeZ4 p u z) (edgeZ4 p w v) = z4Add (edgeZ4 p u v) (edgeZ4 p w z) := by
      intro u v w z
      unfold edgeZ4
      have h : ∀ a b c d' : Fin 4,
          z4Add (z4Sub d' a) (z4Sub b c) = z4Add (z4Sub b a) (z4Sub d' c) := by
        intro a b c d'
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d' <;> decide
      exact h (p u) (p v) (p w) (p z)
    refine ⟨?_, ?_, hrew⟩
    · unfold targetSum; rw [hrew 0 1 2 3]
    · unfold targetSum; rw [hrew 0 1 3 2]
  · intro S d
    refine ⟨?_, ?_, ?_⟩
    · -- Zero-bit case: some component sum ∈ {1, 3}
      intro h0
      have hex1 : ∃ q0 : Fin 4 → Fin 4,
          subsetKeyEq S q0 (fun _ => 0) = true ∧ targetSum q0 0 1 2 3 0 = 1 := by
        unfold isZeroBitSubset at h0
        have hpick : ∀ r : Fin 4, (k4CompSum S r == 1 || k4CompSum S r == 3) = true →
            ∃ q0 : Fin 4 → Fin 4,
              subsetKeyEq S q0 (fun _ => 0) = true ∧ targetSum q0 0 1 2 3 0 = 1 := by
          intro r hr
          rcases exists_ker_shift_of_compSum S r with ⟨hkr, htr⟩
          let qr : Fin 4 → Fin 4 := fun x => if k4Rep S x == r then 1 else 0
          by_cases h1 : k4CompSum S r = 1
          · exact ⟨qr, hkr, htr.trans h1⟩
          · have h3 : k4CompSum S r = 3 := by
              cases hc : k4CompSum S r using Fin.cases with
              | zero => rw [hc] at hr; simp at hr
              | succ j =>
                  fin_cases j
                  · exact absurd hc h1
                  · rw [hc] at hr; simp at hr
                  · exact hc
            have hkr3 : subsetKeyEq S (fun i => z4Mul 3 (qr i)) (fun _ => 0) = true := by
              have h := subsetKeyEq_ker_add S (fun _ => 0) qr hkr 3
              have hz : (fun i => z4Add ((fun _ => (0 : Fin 4)) i) (z4Mul 3 (qr i))) =
                  (fun i => z4Mul 3 (qr i)) := by funext i; exact z4Zero_add _
              rwa [hz] at h
            refine ⟨fun i => z4Mul 3 (qr i), hkr3, ?_⟩
            rw [targetSum_mul, htr, h3]; decide
        by_cases c0 : (k4CompSum S 0 == 1 || k4CompSum S 0 == 3) = true
        · exact hpick 0 c0
        · by_cases c1 : (k4CompSum S 1 == 1 || k4CompSum S 1 == 3) = true
          · exact hpick 1 c1
          · by_cases c2 : (k4CompSum S 2 == 1 || k4CompSum S 2 == 3) = true
            · exact hpick 2 c2
            · have c3 : (k4CompSum S 3 == 1 || k4CompSum S 3 == 3) = true := by
                cases hx0 : (k4CompSum S 0 == 1 || k4CompSum S 0 == 3) <;>
                cases hx1 : (k4CompSum S 1 == 1 || k4CompSum S 1 == 3) <;>
                cases hx2 : (k4CompSum S 2 == 1 || k4CompSum S 2 == 3) <;>
                cases hx3 : (k4CompSum S 3 == 1 || k4CompSum S 3 == 3)
                all_goals first
                  | rfl
                  | (rw [hx0, hx1, hx2, hx3] at h0; cases h0)
                  | exact absurd hx0 c0 | exact absurd hx1 c1 | exact absurd hx2 c2
              exact hpick 3 c3
      rcases hex1 with ⟨q0, hq0_ker, hq0_t⟩
      have hfib_eq : ∀ (p : Fin 4 → Fin 4) (t : Fin 4),
          4 * countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) =
            countStates4 (fun q => subsetKeyEq S q p) := by
        intro p t
        have hstep : ∀ a : Fin 4,
            countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == a) =
              countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == z4Add a 1) := by
          intro a
          have hb := fiber_shift_bij S p q0 d a (z4Add a 1) hq0_ker
          rwa [hq0_t] at hb
        have h01 := hstep 0
        have h12 := hstep 1
        have h23 := hstep 2
        have hsum := fiber_sum_eq_ksz S p d
        rw [Fin.sum_univ_four] at hsum
        have hz01 : z4Add 0 1 = (1 : Fin 4) := by decide
        have hz12 : z4Add 1 1 = (2 : Fin 4) := by decide
        have hz23 : z4Add 2 1 = (3 : Fin 4) := by decide
        rw [hz01] at h01; rw [hz12] at h12; rw [hz23] at h23
        fin_cases t <;> omega
      constructor
      · unfold subsetMI4
        have hinner : ∀ (p : Fin 4 → Fin 4),
            (∑ t : Fin 4,
              ((countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ) /
                (countStates4 (fun q => subsetKeyEq S q p) : ℝ)) *
              Real.log (4 * (countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ) /
                (countStates4 (fun q => subsetKeyEq S q p) : ℝ))) = 0 := by
          intro p
          refine Finset.sum_eq_zero fun t _ => ?_
          have hpos : (countStates4 (fun q => subsetKeyEq S q p) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (countStates4_ker_pos S p).ne'
          have hf4 : 4 * (countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ) =
              (countStates4 (fun q => subsetKeyEq S q p) : ℝ) := by exact_mod_cast hfib_eq p t
          rw [hf4, div_self hpos, Real.log_one, mul_zero]
        rw [show (∑ p0 : Fin 4, ∑ p1 : Fin 4, ∑ p2 : Fin 4, ∑ p3 : Fin 4,
          ∑ t : Fin 4,
            ((countStates4 (fun q => subsetKeyEq S q (mkState4 p0 p1 p2 p3) && targetSum q 0 1 2 3 d == t) : ℝ) /
              (countStates4 (fun q => subsetKeyEq S q (mkState4 p0 p1 p2 p3)) : ℝ)) *
            Real.log (4 * (countStates4 (fun q => subsetKeyEq S q (mkState4 p0 p1 p2 p3) && targetSum q 0 1 2 3 d == t) : ℝ) /
              (countStates4 (fun q => subsetKeyEq S q (mkState4 p0 p1 p2 p3)) : ℝ))) = 0 by
          refine Finset.sum_eq_zero fun p0 _ => Finset.sum_eq_zero fun p1 _ =>
            Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun p3 _ => hinner _]
        ring
      · intro f
        rw [countStates4_eq_sum]
        have hcast :
            ((∑ q : Fin 4 → Fin 4, if targetSum q 0 1 2 3 d == f (subsetKey S q) then (1 : ℕ) else 0 : ℕ) : ℝ) =
              ∑ q : Fin 4 → Fin 4, if targetSum q 0 1 2 3 d == f (subsetKey S q) then (1 : ℝ) else 0 := by
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun q _ => by cases (targetSum q 0 1 2 3 d == f (subsetKey S q)) <;> simp
        rw [hcast, ← avg_over_coset S (fun q => if targetSum q 0 1 2 3 d == f (subsetKey S q) then (1 : ℝ) else 0)]
        have hpt : ∀ p : Fin 4 → Fin 4,
            (∑ q : Fin 4 → Fin 4,
              if subsetKeyEq S q p then
                (if targetSum q 0 1 2 3 d == f (subsetKey S q) then (1 : ℝ) else 0)
              else 0) / (countStates4 (fun q => subsetKeyEq S q p) : ℝ) = 1 / 4 := by
          intro p
          have hrew :
              (∑ q : Fin 4 → Fin 4,
                if subsetKeyEq S q p then
                  (if targetSum q 0 1 2 3 d == f (subsetKey S q) then (1 : ℝ) else 0)
                else 0) =
              (countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == f (subsetKey S p)) : ℝ) := by
            rw [countStates4_eq_sum, Nat.cast_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hqp : subsetKeyEq S q p = true
            · rw [if_pos hqp, hkey_eq_of_subsetKeyEq S p q hqp, hqp, Bool.true_and]
              cases (targetSum q 0 1 2 3 d == f (subsetKey S p)) <;> simp
            · have hf : subsetKeyEq S q p = false := by
                cases hx : subsetKeyEq S q p
                · rfl
                · exact absurd hx hqp
              rw [hf]; simp
          rw [hrew]
          have hpos : (countStates4 (fun q => subsetKeyEq S q p) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (countStates4_ker_pos S p).ne'
          have hf4 : 4 * (countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == f (subsetKey S p)) : ℝ) =
              (countStates4 (fun q => subsetKeyEq S q p) : ℝ) := by exact_mod_cast hfib_eq p (f (subsetKey S p))
          field_simp [hpos]
          linarith
        simp_rw [hpt]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_states4]
        norm_num
    · -- One-bit case: unique mask 18 = {(0,2), (1,3)}
      intro h1
      have hm18 : maskOfSubset S = ⟨18, by decide⟩ := comp1_mask_counts.2.2.2 S h1
      have hS18 : S = subsetOfMask ⟨18, by decide⟩ := by
        rw [← hm18, subsetOfMask_maskOfSubset S]
      have hcs_even : ∀ r : Fin 4, k4CompSum S r = 0 ∨ k4CompSum S r = 2 := by
        intro r
        rw [hS18]
        fin_cases r <;> decide
      have hex2 : ∃ q0 : Fin 4 → Fin 4,
          subsetKeyEq S q0 (fun _ => 0) = true ∧ targetSum q0 0 1 2 3 0 = 2 := by
        rw [hS18]
        rcases exists_ker_shift_of_compSum (subsetOfMask ⟨18, by decide⟩) 0 with ⟨hk0, ht0⟩
        exact ⟨_, hk0, ht0.trans (by decide)⟩
      rcases hex2 with ⟨q0, hq0_ker, hq0_t⟩
      have hpar_const : ∀ (p q : Fin 4 → Fin 4), subsetKeyEq S q p = true →
          targetSum q 0 1 2 3 d = targetSum p 0 1 2 3 d ∨
            targetSum q 0 1 2 3 d = z4Add (targetSum p 0 1 2 3 d) 2 := by
        intro p q hqp
        let z : Fin 4 → Fin 4 := fun i => z4Sub (q i) (p i)
        have hz_ker : subsetKeyEq S z (fun _ => 0) = true := by
          rw [subsetKeyEq_iff_ker] at hqp ⊢
          intro e hSe
          have hz0 : ∀ a : Fin 4, z4Sub a 0 = a := fun a => by fin_cases a <;> decide
          rw [hz0, hz0]
          exact hqp e hSe
        have ht_z := targetSum_eq_sum_compSum S z hz_ker
        have hmul_even : ∀ a c : Fin 4, c = 0 ∨ c = 2 → z4Mul a c = 0 ∨ z4Mul a c = 2 := by
          intro a c hc
          rcases hc with rfl | rfl <;> fin_cases a <;> decide
        have hadd_even : ∀ x y : Fin 4, (x = 0 ∨ x = 2) → (y = 0 ∨ y = 2) →
            z4Add x y = 0 ∨ z4Add x y = 2 := by
          intro x y hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
        have hz_even : targetSum z 0 1 2 3 0 = 0 ∨ targetSum z 0 1 2 3 0 = 2 := by
          rw [ht_z]
          exact hadd_even _ _
            (hadd_even _ _ (hmul_even _ _ (hcs_even 0)) (hmul_even _ _ (hcs_even 1)))
            (hadd_even _ _ (hmul_even _ _ (hcs_even 2)) (hmul_even _ _ (hcs_even 3)))
        have hq_eq : q = fun i => z4Add (p i) (z i) := by
          funext i; dsimp only [z]; rw [z4Add_comm, z4Sub_add_cancel]
        rw [hq_eq, targetSum_shift_add]
        rcases hz_even with h0' | h2'
        · left; rw [h0', z4Add_zero]
        · right; rw [h2']
      have hfib_1bit : ∀ (p : Fin 4 → Fin 4) (t : Fin 4),
          2 * countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) =
            if t = targetSum p 0 1 2 3 d ∨ t = z4Add (targetSum p 0 1 2 3 d) 2
            then countStates4 (fun q => subsetKeyEq S q p) else 0 := by
        intro p t
        have hzero_other : ∀ t' : Fin 4,
            ¬(t' = targetSum p 0 1 2 3 d ∨ t' = z4Add (targetSum p 0 1 2 3 d) 2) →
            countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t') = 0 := by
          intro t' hnot
          rw [countStates4_eq_sum]
          refine Finset.sum_eq_zero fun q _ => ?_
          by_cases hqp : subsetKeyEq S q p = true
          · rw [hqp, Bool.true_and]
            have hne : targetSum q 0 1 2 3 d ≠ t' := fun heq => by
              rcases hpar_const p q hqp with ha | hb
              · exact hnot (Or.inl (heq.symm.trans ha))
              · exact hnot (Or.inr (heq.symm.trans hb))
            rw [fin4_beq_eq_false hne]
            rfl
          · have hf : subsetKeyEq S q p = false := by
              cases hx : subsetKeyEq S q p
              · rfl
              · exact absurd hx hqp
            rw [hf, Bool.false_and]
            rfl
        have hpair :
            countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == targetSum p 0 1 2 3 d) =
              countStates4 (fun q => subsetKeyEq S q p &&
                targetSum q 0 1 2 3 d == z4Add (targetSum p 0 1 2 3 d) 2) := by
          have hb := fiber_shift_bij S p q0 d (targetSum p 0 1 2 3 d)
            (z4Add (targetSum p 0 1 2 3 d) 2) hq0_ker
          rwa [hq0_t] at hb
        have hsum := fiber_sum_eq_ksz S p d
        have hsplit :
            (∑ x : Fin 4, countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == x)) =
              countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == targetSum p 0 1 2 3 d) +
              countStates4 (fun q => subsetKeyEq S q p &&
                targetSum q 0 1 2 3 d == z4Add (targetSum p 0 1 2 3 d) 2) := by
          rw [Fin.sum_univ_four]
          fin_cases ht : targetSum p 0 1 2 3 d
          · have hz1 := hzero_other 1 (by rw [ht]; decide)
            have hz3 := hzero_other 3 (by rw [ht]; decide)
            rw [hz1, hz3]; omega
          · have hz0 := hzero_other 0 (by rw [ht]; decide)
            have hz2 := hzero_other 2 (by rw [ht]; decide)
            rw [hz0, hz2]; omega
          · have hz1 := hzero_other 1 (by rw [ht]; decide)
            have hz3 := hzero_other 3 (by rw [ht]; decide)
            rw [hz1, hz3]; omega
          · have hz0 := hzero_other 0 (by rw [ht]; decide)
            have hz2 := hzero_other 2 (by rw [ht]; decide)
            rw [hz0, hz2]; omega
        rw [hsplit] at hsum
        by_cases ht_in : t = targetSum p 0 1 2 3 d ∨ t = z4Add (targetSum p 0 1 2 3 d) 2
        · rw [if_pos ht_in]
          rcases ht_in with rfl | rfl <;> omega
        · rw [if_neg ht_in, hzero_other t ht_in]
      constructor
      · unfold subsetMI4
        rw [sum_states4_eq_sum_fn]
        have hpt : ∀ p : Fin 4 → Fin 4,
            (∑ t : Fin 4,
              ((countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ) /
                (countStates4 (fun q => subsetKeyEq S q p) : ℝ)) *
              Real.log (4 * (countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ) /
                (countStates4 (fun q => subsetKeyEq S q p) : ℝ))) = Real.log 2 := by
          intro p
          have hpos : (countStates4 (fun q => subsetKeyEq S q p) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (countStates4_ker_pos S p).ne'
          have hterm : ∀ t : Fin 4,
              ((countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ) /
                (countStates4 (fun q => subsetKeyEq S q p) : ℝ)) *
              Real.log (4 * (countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ) /
                (countStates4 (fun q => subsetKeyEq S q p) : ℝ)) =
              if t = targetSum p 0 1 2 3 d ∨ t = z4Add (targetSum p 0 1 2 3 d) 2
              then (1 / 2 : ℝ) * Real.log 2 else 0 := by
            intro t
            have hf := hfib_1bit p t
            by_cases hin : t = targetSum p 0 1 2 3 d ∨ t = z4Add (targetSum p 0 1 2 3 d) 2
            · rw [if_pos hin] at hf ⊢
              have hfr : 2 * (countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ) =
                  (countStates4 (fun q => subsetKeyEq S q p) : ℝ) := by exact_mod_cast hf
              have h1 : (countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ) /
                  (countStates4 (fun q => subsetKeyEq S q p) : ℝ) = 1 / 2 := by
                field_simp [hpos]; linarith
              have h2 : 4 * (countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ) /
                  (countStates4 (fun q => subsetKeyEq S q p) : ℝ) = 2 := by
                field_simp [hpos]; linarith
              rw [h1, h2]
            · rw [if_neg hin] at hf ⊢
              have hf0 : (countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ) = 0 := by
                have hn : countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) = 0 := by omega
                exact_mod_cast hn
              rw [hf0, zero_div, zero_mul]
          simp_rw [hterm]
          rw [Fin.sum_univ_four]
          fin_cases ht : targetSum p 0 1 2 3 d <;> norm_num <;> ring
        simp_rw [hpt]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_states4]
        ring
      · intro f
        rw [countStates4_eq_sum]
        have hcast :
            ((∑ q : Fin 4 → Fin 4, if targetSum q 0 1 2 3 d == f (subsetKey S q) then (1 : ℕ) else 0 : ℕ) : ℝ) =
              ∑ q : Fin 4 → Fin 4, if targetSum q 0 1 2 3 d == f (subsetKey S q) then (1 : ℝ) else 0 := by
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun q _ => by cases (targetSum q 0 1 2 3 d == f (subsetKey S q)) <;> simp
        rw [hcast, ← avg_over_coset S (fun q => if targetSum q 0 1 2 3 d == f (subsetKey S q) then (1 : ℝ) else 0)]
        have hle_pt : ∀ p : Fin 4 → Fin 4,
            (∑ q : Fin 4 → Fin 4,
              if subsetKeyEq S q p then
                (if targetSum q 0 1 2 3 d == f (subsetKey S q) then (1 : ℝ) else 0)
              else 0) / (countStates4 (fun q => subsetKeyEq S q p) : ℝ) ≤ 1 / 2 := by
          intro p
          have hrew :
              (∑ q : Fin 4 → Fin 4,
                if subsetKeyEq S q p then
                  (if targetSum q 0 1 2 3 d == f (subsetKey S q) then (1 : ℝ) else 0)
                else 0) =
              (countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == f (subsetKey S p)) : ℝ) := by
            rw [countStates4_eq_sum, Nat.cast_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hqp : subsetKeyEq S q p = true
            · rw [if_pos hqp, hkey_eq_of_subsetKeyEq S p q hqp, hqp, Bool.true_and]
              cases (targetSum q 0 1 2 3 d == f (subsetKey S p)) <;> simp
            · have hf : subsetKeyEq S q p = false := by
                cases hx : subsetKeyEq S q p
                · rfl
                · exact absurd hx hqp
              rw [hf]; simp
          rw [hrew]
          have hpos : 0 < (countStates4 (fun q => subsetKeyEq S q p) : ℝ) :=
            Nat.cast_pos.mpr (countStates4_ker_pos S p)
          have hfib := hfib_1bit p (f (subsetKey S p))
          have hle_nat : 2 * countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == f (subsetKey S p)) ≤
              countStates4 (fun q => subsetKeyEq S q p) := by
            by_cases hin : f (subsetKey S p) = targetSum p 0 1 2 3 d ∨
                f (subsetKey S p) = z4Add (targetSum p 0 1 2 3 d) 2
            · rw [if_pos hin] at hfib; omega
            · rw [if_neg hin] at hfib; omega
          have hle_r : 2 * (countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == f (subsetKey S p)) : ℝ) ≤
              (countStates4 (fun q => subsetKeyEq S q p) : ℝ) := by exact_mod_cast hle_nat
          rw [div_le_iff₀ hpos]
          linarith
        have hsum_le :
            (∑ p : Fin 4 → Fin 4,
              (∑ q : Fin 4 → Fin 4,
                if subsetKeyEq S q p then
                  (if targetSum q 0 1 2 3 d == f (subsetKey S q) then (1 : ℝ) else 0)
                else 0) / (countStates4 (fun q => subsetKeyEq S q p) : ℝ)) ≤
            ∑ _ : Fin 4 → Fin 4, (1 / 2 : ℝ) :=
          Finset.sum_le_sum fun p _ => hle_pt p
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_states4] at hsum_le
        linarith
    · -- Two-bit case: every component sum is 0 mod 4
      intro h2
      have hcs0 : ∀ r : Fin 4, k4CompSum S r = 0 := by
        have hnot0 : isZeroBitSubset S = false := by
          unfold isTwoBitSubset at h2
          cases hx : isZeroBitSubset S
          · rfl
          · rw [hx] at h2; simp at h2
        have hnot1 : isOneBitSubset S = false := by
          unfold isTwoBitSubset at h2
          cases hx : isOneBitSubset S
          · rfl
          · rw [hx] at h2; simp at h2
        have hzero_of_ne : ∀ x : Fin 4,
            (x == 1 || x == 3) = false → (x == 2) = false → x = 0 := by
          intro x h13 h2'
          fin_cases x
          · rfl
          · exact absurd h13 (by decide)
          · exact absurd h2' (by decide)
          · exact absurd h13 (by decide)
        unfold isZeroBitSubset at hnot0
        unfold isOneBitSubset at hnot1
        rw [hnot0] at hnot1
        simp only [Bool.not_false, Bool.true_and, Bool.or_eq_false_iff] at hnot0 hnot1
        intro r
        fin_cases r
        · exact hzero_of_ne _ hnot0.1.1.1 hnot1.1.1.1
        · exact hzero_of_ne _ hnot0.1.1.2 hnot1.1.1.2
        · exact hzero_of_ne _ hnot0.1.2 hnot1.1.2
        · exact hzero_of_ne _ hnot0.2 hnot1.2
      have hdet : ∀ (p q : Fin 4 → Fin 4), subsetKeyEq S q p = true →
          targetSum q 0 1 2 3 d = targetSum p 0 1 2 3 d := by
        intro p q hqp
        let z : Fin 4 → Fin 4 := fun i => z4Sub (q i) (p i)
        have hz_ker : subsetKeyEq S z (fun _ => 0) = true := by
          rw [subsetKeyEq_iff_ker] at hqp ⊢
          intro e hSe
          have hz0 : ∀ a : Fin 4, z4Sub a 0 = a := fun a => by fin_cases a <;> decide
          rw [hz0, hz0]
          exact hqp e hSe
        have ht_z := targetSum_eq_sum_compSum S z hz_ker
        rw [hcs0 0, hcs0 1, hcs0 2, hcs0 3] at ht_z
        simp only [z4Mul_zero, z4Add_zero] at ht_z
        have hq_eq : q = fun i => z4Add (p i) (z i) := by
          funext i; dsimp only [z]; rw [z4Add_comm, z4Sub_add_cancel]
        rw [hq_eq, targetSum_shift_add, ht_z, z4Add_zero]
      constructor
      · unfold subsetMI4
        rw [sum_states4_eq_sum_fn]
        have hpt : ∀ p : Fin 4 → Fin 4,
            (∑ t : Fin 4,
              ((countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ) /
                (countStates4 (fun q => subsetKeyEq S q p) : ℝ)) *
              Real.log (4 * (countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ) /
                (countStates4 (fun q => subsetKeyEq S q p) : ℝ))) = 2 * Real.log 2 := by
          intro p
          have hpos : (countStates4 (fun q => subsetKeyEq S q p) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (countStates4_ker_pos S p).ne'
          rw [Finset.sum_eq_single (targetSum p 0 1 2 3 d)]
          · have hfull : countStates4 (fun q => subsetKeyEq S q p &&
                targetSum q 0 1 2 3 d == targetSum p 0 1 2 3 d) =
              countStates4 (fun q => subsetKeyEq S q p) := by
              rw [countStates4_eq_sum, countStates4_eq_sum]
              refine Finset.sum_congr rfl fun q _ => ?_
              by_cases hqp : subsetKeyEq S q p = true
              · rw [hqp, Bool.true_and, fin4_beq_eq_true (hdet p q hqp)]
              · have hf : subsetKeyEq S q p = false := by
                  cases hx : subsetKeyEq S q p
                  · rfl
                  · exact absurd hx hqp
                rw [hf, Bool.false_and]
            rw [hfull, div_self hpos, one_mul]
            have h4 : 4 * (countStates4 (fun q => subsetKeyEq S q p) : ℝ) /
                (countStates4 (fun q => subsetKeyEq S q p) : ℝ) = (2 : ℝ) * 2 := by
              field_simp [hpos]; norm_num
            rw [h4, Real.log_mul (by norm_num) (by norm_num)]
            ring
          · intro t _ hne
            have hz : countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) = 0 := by
              rw [countStates4_eq_sum]
              refine Finset.sum_eq_zero fun q _ => ?_
              by_cases hqp : subsetKeyEq S q p = true
              · rw [hqp, Bool.true_and, fin4_beq_eq_false (by rw [hdet p q hqp]; exact Ne.symm hne)]
                rfl
              · have hf : subsetKeyEq S q p = false := by
                  cases hx : subsetKeyEq S q p
                  · rfl
                  · exact absurd hx hqp
                rw [hf, Bool.false_and]; rfl
            rw [hz]; simp
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp_rw [hpt]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_states4]
        ring
      · classical
        refine ⟨fun k =>
          if h : ∃ p : Fin 4 → Fin 4, subsetKey S p = k then
            targetSum (Classical.choose h) 0 1 2 3 d
          else 0, ?_⟩
        intro p
        have hex : ∃ q : Fin 4 → Fin 4, subsetKey S q = subsetKey S p := ⟨p, rfl⟩
        rw [dif_pos hex]
        have hch := Classical.choose_spec hex
        have hkeq : subsetKeyEq S (Classical.choose hex) p = true := by
          rw [subsetKeyEq_iff_ker]
          intro e hSe
          have he := congrFun hch e
          unfold subsetKey at he
          rw [if_pos hSe, if_pos hSe] at he
          exact (z4Sub_eq_iff_edge_eq (Classical.choose hex (k4U e)) (Classical.choose hex (k4V e))
            (p (k4U e)) (p (k4V e))).mp he
        exact (hdet p (Classical.choose hex) hkeq).symm

/-- Coboundary shift of a `ℤ₄` edge labeling `k` by node gauge `δτ : Fin n → Fin 4`. -/
def z4CoboundaryShift {n : ℕ} (k : Fin n → Fin n → Fin 4) (δτ : Fin n → Fin 4)
    (i j : Fin n) : Fin 4 :=
  z4Add (k i j) (z4Sub (δτ j) (δτ i))

/-- **Theorem 5 (`discrete_coboundary_blindness`)**:
Shifting any `ℤ₄` edge labeling by a coboundary `δτ j - δτ i (mod 4)`:
1. Preserves `100%` of triangle cocycle holonomies `k_ij + k_jl + k_li (mod 4)` (so closed
   `0 mod 4` cocycles remain `0 mod 4` on every triangle);
2. Maps every cross-gauge edge (`δτ i ≠ δτ j`) strictly off truth (`0%` truth on cross edges);
3. Concrete `K₄` `2-neg / 2-pos` CFO coboundary `δτ = (0, 0, 1, 1)` leaves all `4/4` triangles
   `0 mod 4` closed while shifting `100%` of cross-CFO node pairs off truth. -/
theorem discrete_coboundary_blindness :
    (∀ {n : ℕ} (k : Fin n → Fin n → Fin 4) (δτ : Fin n → Fin 4) (i j l : Fin n),
      z4Add (z4Add (z4CoboundaryShift k δτ i j) (z4CoboundaryShift k δτ j l))
        (z4CoboundaryShift k δτ l i) =
      z4Add (z4Add (k i j) (k j l)) (k l i)) ∧
    (∀ {n : ℕ} (k : Fin n → Fin n → Fin 4) (δτ : Fin n → Fin 4) (i j : Fin n),
      δτ i ≠ δτ j → z4CoboundaryShift k δτ i j ≠ k i j) ∧
    (∀ (p : Fin 4 → Fin 4),
      let k := fun i j : Fin 4 => edgeZ4 p i j
      let δτ : Fin 4 → Fin 4 := mkState4 0 0 1 1
      let k' := z4CoboundaryShift k δτ
      (∀ i j l : Fin 4, z4Add (z4Add (k' i j) (k' j l)) (k' l i) = 0) ∧
      (∀ i j : Fin 4, δτ i ≠ δτ j → k' i j ≠ k i j) ∧
      (k' 0 2 ≠ k 0 2 ∧ k' 0 3 ≠ k 0 3 ∧ k' 1 2 ≠ k 1 2 ∧ k' 1 3 ≠ k 1 3 ∧
        k' 2 0 ≠ k 2 0 ∧ k' 3 0 ≠ k 3 0 ∧ k' 2 1 ≠ k 2 1 ∧ k' 3 1 ≠ k 3 1)) := by
  have htri : ∀ {n : ℕ} (k : Fin n → Fin n → Fin 4) (δτ : Fin n → Fin 4) (i j l : Fin n),
      z4Add (z4Add (z4CoboundaryShift k δτ i j) (z4CoboundaryShift k δτ j l))
        (z4CoboundaryShift k δτ l i) =
      z4Add (z4Add (k i j) (k j l)) (k l i) := by
    intro _ k δτ i j l
    unfold z4CoboundaryShift
    have h : ∀ (a b c x y z : Fin 4),
        z4Add (z4Add (z4Add a (z4Sub y x)) (z4Add b (z4Sub z y))) (z4Add c (z4Sub x z)) =
          z4Add (z4Add a b) c := by
      intro a b c x y z
      have hz_cancel : z4Add (z4Add (z4Sub y x) (z4Sub z y)) (z4Sub x z) = 0 := by
        fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
      have hr : z4Add (z4Add (z4Add a (z4Sub y x)) (z4Add b (z4Sub z y))) (z4Add c (z4Sub x z)) =
          z4Add (z4Add (z4Add a b) c) (z4Add (z4Add (z4Sub y x) (z4Sub z y)) (z4Sub x z)) := by
        rw [z4Add_swap4 a (z4Sub y x) b (z4Sub z y),
            z4Add_swap4 (z4Add a b) (z4Add (z4Sub y x) (z4Sub z y)) c (z4Sub x z)]
      rw [hr, hz_cancel, z4Add_zero]
    exact h (k i j) (k j l) (k l i) (δτ i) (δτ j) (δτ l)
  have hne : ∀ {n : ℕ} (k : Fin n → Fin n → Fin 4) (δτ : Fin n → Fin 4) (i j : Fin n),
      δτ i ≠ δτ j → z4CoboundaryShift k δτ i j ≠ k i j := by
    intro _ k δτ i j hδ hEq
    unfold z4CoboundaryShift at hEq
    have hs : z4Sub (δτ j) (δτ i) = 0 := by
      have hc : z4Sub (z4Add (k i j) (z4Sub (δτ j) (δτ i))) (k i j) = z4Sub (k i j) (k i j) :=
        congrArg (fun x => z4Sub x (k i j)) hEq
      rw [z4Add_comm, z4Add_sub_cancel, z4Sub_self] at hc
      exact hc
    exact hδ ((z4Sub_eq_zero_iff (δτ j) (δτ i)).mp hs).symm
  refine ⟨htri, hne, ?_⟩
  intro p
  dsimp only
  refine ⟨?_, fun i j h => hne _ _ i j h,
    hne _ _ 0 2 (by decide), hne _ _ 0 3 (by decide),
    hne _ _ 1 2 (by decide), hne _ _ 1 3 (by decide),
    hne _ _ 2 0 (by decide), hne _ _ 3 0 (by decide),
    hne _ _ 2 1 (by decide), hne _ _ 3 1 (by decide)⟩
  intro i j l
  rw [htri]
  unfold edgeZ4
  have hz3 : ∀ a b c : Fin 4, z4Add (z4Add (z4Sub b a) (z4Sub c b)) (z4Sub a c) = 0 := by
    intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  exact hz3 (p i) (p j) (p l)

/-! ## Section 4: `EM2` `K₄` Holonomy Contraction Factor (`operators_s20c.py`) -/

/-- Exact normalized linearized 1-layer `EM2` step on the invariant `K₄` 2D phase subspace
`(x = θ₀₁, y = θ₀₂ = θ₀₃ = -θ₁₂ = -θ₁₃, θ₂₃ = 0)` with `μ = α / (3 + τ_deg)`. -/
noncomputable def em2LinStep (μ : ℝ) (xy : ℝ × ℝ) : ℝ × ℝ :=
  ((xy.1 + 4 * μ * xy.2) / (1 + 2 * μ), (xy.2 + μ * xy.1) / (1 + 2 * μ))

/-- Triangle holonomy defect `H = θ₀₁ + θ₁₂ + θ₂₀ = x - 2 * y` on the invariant subspace. -/
def holDefect (xy : ℝ × ℝ) : ℝ :=
  xy.1 - 2 * xy.2

/-- **Theorem 6 (`em2_k4_holonomy_contraction_factor`)**:
Matches `operators_s20c.py` (`EM2_ALPHA = 65 / 100`, `W = 512`, `τ_deg = 0.25 / √512`,
`μ = α / (3 + τ_deg)`):
1. Each linearized `EM2` layer contracts `holDefect` by exact eigenvalue `(1 - 2μ) / (1 + 2μ)`,
   so 2 layers contract by exact factor `λ = ((1 - 2μ) / (1 + 2μ))²`;
2. At `α₀₁ = π` (`G₀₁ = -1`, other 5 edges `+1`), the unnormalized message-passing update
   `H₀₁ = -1 + 2μ, H₀₂ = 1, H₂₃ = 1 + 2μ` preserves every edge sign (`W₀₁₂ = -1`, `|1 - W₀₁₂| = 2`)
   for all `0 < 2μ < 1`;
3. For `α = 65 / 100, W = 512`, `0.157 < λ < 0.158 < 1 / 5` (exact `0.157528`) and
   `√2 * λ < 1 / 2`. -/
theorem em2_k4_holonomy_contraction_factor :
    (∀ (μ : ℝ) (xy : ℝ × ℝ), 1 + 2 * μ ≠ 0 →
      holDefect (em2LinStep μ xy) = ((1 - 2 * μ) / (1 + 2 * μ)) * holDefect xy ∧
      holDefect (em2LinStep μ (em2LinStep μ xy)) =
        ((1 - 2 * μ) / (1 + 2 * μ)) ^ 2 * holDefect xy) ∧
    (∀ μ : ℝ, 0 < 2 * μ → 2 * μ < 1 →
      (-1 + 2 * μ < 0 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 + 2 * μ)) ∧
    (let τ_deg : ℝ := (1 / 4 : ℝ) / Real.sqrt 512
     let μ : ℝ := (65 / 100 : ℝ) / (3 + τ_deg)
     let lam : ℝ := ((1 - 2 * μ) / (1 + 2 * μ)) ^ 2
     (0.157 : ℝ) < lam ∧ lam < (0.158 : ℝ) ∧ lam < (1 / 5 : ℝ) ∧
       Real.sqrt 2 * lam < (1 / 2 : ℝ)) := by
  have h1 : ∀ (μ : ℝ) (xy : ℝ × ℝ), 1 + 2 * μ ≠ 0 →
      holDefect (em2LinStep μ xy) = ((1 - 2 * μ) / (1 + 2 * μ)) * holDefect xy := by
    intro μ xy hne
    unfold holDefect em2LinStep
    dsimp only
    field_simp [hne]
    ring
  refine ⟨fun μ xy hne => ⟨h1 μ xy hne, ?_⟩, fun μ hpos hlt => ⟨by linarith, by norm_num, by linarith⟩, ?_⟩
  · rw [h1 μ (em2LinStep μ xy) hne, h1 μ xy hne]
    ring
  · dsimp only
    have h22 : (22 : ℝ) < Real.sqrt 512 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have h23 : Real.sqrt 512 < (23 : ℝ) := by
      calc Real.sqrt 512 < Real.sqrt ((23 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 23 := Real.sqrt_sq (by norm_num)
    set τ_deg : ℝ := (1 / 4 : ℝ) / Real.sqrt 512
    have htd_lo : (1 / 92 : ℝ) < τ_deg := by
      dsimp only [τ_deg]; rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
    have htd_hi : τ_deg < (1 / 88 : ℝ) := by
      dsimp only [τ_deg]; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    set μ : ℝ := (65 / 100 : ℝ) / (3 + τ_deg)
    have hμ_lo : (286 / 1325 : ℝ) < μ := by
      dsimp only [μ]
      calc (286 / 1325 : ℝ) = (65 / 100 : ℝ) / (3 + 1 / 88) := by norm_num
        _ < (65 / 100 : ℝ) / (3 + τ_deg) :=
          div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
    have hμ_hi : μ < (299 / 1385 : ℝ) := by
      dsimp only [μ]
      calc (65 / 100 : ℝ) / (3 + τ_deg)
          < (65 / 100 : ℝ) / (3 + 1 / 92) :=
            div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
        _ = (299 / 1385 : ℝ) := by norm_num
    have hμ_pos : 0 < μ := by linarith
    have h2μ_lt1 : 2 * μ < 1 := by linarith
    have hden_pos : 0 < 1 + 2 * μ := by linarith
    have hrat_lo : (3968 / 10000 : ℝ) < (1 - 2 * μ) / (1 + 2 * μ) := by
      rw [lt_div_iff₀ hden_pos]; linarith
    have hrat_hi : (1 - 2 * μ) / (1 + 2 * μ) < (3970 / 10000 : ℝ) := by
      rw [div_lt_iff₀ hden_pos]; linarith
    have hlam_lo : (0.157 : ℝ) < ((1 - 2 * μ) / (1 + 2 * μ)) ^ 2 := by nlinarith
    have hlam_hi : ((1 - 2 * μ) / (1 + 2 * μ)) ^ 2 < (0.158 : ℝ) := by nlinarith
    have hsqrt2 : Real.sqrt 2 < (3 / 2 : ℝ) := by
      calc Real.sqrt 2 < Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 3 / 2 := Real.sqrt_sq (by norm_num)
    exact ⟨hlam_lo, hlam_hi, by linarith, by nlinarith [Real.sqrt_nonneg 2]⟩

/-! ## Section 5: Hardware Appendix (`HW1`–`HW7`) & Coupling Proposition 1 -/

/-- Scalar 3-point Bargmann triple `W₀₁₂ = (z₀ * conj z₁) * (z₁ * conj z₂) * (z₂ * conj z₀)`. -/
def bargmannScalar (z0 z1 z2 : ℂ) : ℂ :=
  (z0 * starRingEnd ℂ z1) * (z1 * starRingEnd ℂ z2) * (z2 * starRingEnd ℂ z0)

/-- Normalized Hermitian inner product on `ℂ^L`. -/
noncomputable def innerL {L : ℕ} (a b : Fin L → ℂ) : ℂ :=
  (∑ t : Fin L, starRingEnd ℂ (a t) * b t) / (L : ℂ)

/-- **Theorem 7 (`unitary_cfo_bargmann_invariance`)**:
Global unitary phase rotations `z_k ↦ exp(i * φ_k) * z_k` leave the scalar Bargmann triple
identically invariant, and global linear CFO `z_k[t] ↦ exp(i * (φ_k + ω * (m_k * L + t))) * z_k[t]`
leaves the vector-valued 3-point Bargmann triple `⟨z₀, z₁⟩ ⟨z₁, z₂⟩ ⟨z₂, z₀⟩` identically invariant. -/
theorem unitary_cfo_bargmann_invariance :
    (∀ (φ0 φ1 φ2 : ℝ) (z0 z1 z2 : ℂ),
      bargmannScalar
        (Complex.exp ((φ0 : ℂ) * Complex.I) * z0)
        (Complex.exp ((φ1 : ℂ) * Complex.I) * z1)
        (Complex.exp ((φ2 : ℂ) * Complex.I) * z2) =
      bargmannScalar z0 z1 z2) ∧
    (∀ {L : ℕ} (ω φ0 φ1 φ2 : ℝ) (m0 m1 m2 : ℝ) (z0 z1 z2 : Fin L → ℂ),
      let rot := fun (φ m : ℝ) (z : Fin L → ℂ) (t : Fin L) =>
        Complex.exp (((φ + ω * (m * (L : ℝ) + (t.val : ℝ)) : ℝ) : ℂ) * Complex.I) * z t
      innerL (rot φ0 m0 z0) (rot φ1 m1 z1) *
        innerL (rot φ1 m1 z1) (rot φ2 m2 z2) *
        innerL (rot φ2 m2 z2) (rot φ0 m0 z0) =
      innerL z0 z1 * innerL z1 z2 * innerL z2 z0) := by
  have hexp_cancel : ∀ (a b : ℝ),
      starRingEnd ℂ (Complex.exp ((a : ℂ) * Complex.I)) * Complex.exp ((b : ℂ) * Complex.I) =
        Complex.exp (((b - a : ℝ) : ℂ) * Complex.I) := by
    intro a b
    rw [conj_exp_mul_I, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    congr 2; ring
  constructor
  · intro φ0 φ1 φ2 z0 z1 z2
    unfold bargmannScalar
    have hrot : ∀ (a b : ℝ) (u v : ℂ),
        (Complex.exp ((a : ℂ) * Complex.I) * u) *
          starRingEnd ℂ (Complex.exp ((b : ℂ) * Complex.I) * v) =
        Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) * (u * starRingEnd ℂ v) := by
      intro a b u v
      rw [map_mul]
      calc (Complex.exp ((a : ℂ) * Complex.I) * u) *
              (starRingEnd ℂ (Complex.exp ((b : ℂ) * Complex.I)) * starRingEnd ℂ v)
          = (starRingEnd ℂ (Complex.exp ((b : ℂ) * Complex.I)) *
              Complex.exp ((a : ℂ) * Complex.I)) * (u * starRingEnd ℂ v) := by ring
        _ = Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) * (u * starRingEnd ℂ v) := by
            rw [hexp_cancel]
    rw [hrot φ0 φ1 z0 z1, hrot φ1 φ2 z1 z2, hrot φ2 φ0 z2 z0]
    have hsum1 :
        Complex.exp (((φ0 - φ1 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((φ1 - φ2 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((φ2 - φ0 : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← add_mul, ← add_mul,
        ← Complex.ofReal_add, ← Complex.ofReal_add]
      have hz : (φ0 - φ1) + (φ1 - φ2) + (φ2 - φ0) = 0 := by ring
      rw [hz, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    calc _ = (Complex.exp (((φ0 - φ1 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((φ1 - φ2 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((φ2 - φ0 : ℝ) : ℂ) * Complex.I)) *
              ((z0 * starRingEnd ℂ z1) * (z1 * starRingEnd ℂ z2) * (z2 * starRingEnd ℂ z0)) := by ring
      _ = _ := by rw [hsum1, one_mul]
  · intro L ω φ0 φ1 φ2 m0 m1 m2 z0 z1 z2
    dsimp only
    have hip_rot : ∀ (fa fb ma mb : ℝ) (za zb : Fin L → ℂ),
        innerL (fun t => Complex.exp (((fa + ω * (ma * (L : ℝ) + (t.val : ℝ)) : ℝ) : ℂ) * Complex.I) * za t)
               (fun t => Complex.exp (((fb + ω * (mb * (L : ℝ) + (t.val : ℝ)) : ℝ) : ℂ) * Complex.I) * zb t) =
        Complex.exp ((((fb - fa) + ω * (mb - ma) * (L : ℝ) : ℝ) : ℂ) * Complex.I) * innerL za zb := by
      intro fa fb ma mb za zb
      unfold innerL
      rw [mul_div_assoc', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_mul]
      calc (starRingEnd ℂ (Complex.exp (((fa + ω * (ma * (L : ℝ) + (t.val : ℝ)) : ℝ) : ℂ) * Complex.I)) *
              starRingEnd ℂ (za t)) *
              (Complex.exp (((fb + ω * (mb * (L : ℝ) + (t.val : ℝ)) : ℝ) : ℂ) * Complex.I) * zb t)
          = (starRingEnd ℂ (Complex.exp (((fa + ω * (ma * (L : ℝ) + (t.val : ℝ)) : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((fb + ω * (mb * (L : ℝ) + (t.val : ℝ)) : ℝ) : ℂ) * Complex.I)) *
              (starRingEnd ℂ (za t) * zb t) := by ring
        _ = Complex.exp ((((fb - fa) + ω * (mb - ma) * (L : ℝ) : ℝ) : ℂ) * Complex.I) *
              (starRingEnd ℂ (za t) * zb t) := by
            rw [hexp_cancel]
            congr 3; ring
    rw [hip_rot φ0 φ1 m0 m1 z0 z1, hip_rot φ1 φ2 m1 m2 z1 z2, hip_rot φ2 φ0 m2 m0 z2 z0]
    have h1 :
        Complex.exp ((((φ1 - φ0) + ω * (m1 - m0) * (L : ℝ) : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((((φ2 - φ1) + ω * (m2 - m1) * (L : ℝ) : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((((φ0 - φ2) + ω * (m0 - m2) * (L : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← add_mul, ← add_mul,
        ← Complex.ofReal_add, ← Complex.ofReal_add]
      have hz : ((φ1 - φ0) + ω * (m1 - m0) * (L : ℝ)) +
          ((φ2 - φ1) + ω * (m2 - m1) * (L : ℝ)) +
          ((φ0 - φ2) + ω * (m0 - m2) * (L : ℝ)) = 0 := by ring
      rw [hz, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    calc _ = (Complex.exp ((((φ1 - φ0) + ω * (m1 - m0) * (L : ℝ) : ℝ) : ℂ) * Complex.I) *
              Complex.exp ((((φ2 - φ1) + ω * (m2 - m1) * (L : ℝ) : ℝ) : ℂ) * Complex.I) *
              Complex.exp ((((φ0 - φ2) + ω * (m0 - m2) * (L : ℝ) : ℝ) : ℂ) * Complex.I)) *
              (innerL z0 z1 * innerL z1 z2 * innerL z2 z0) := by ring
      _ = _ := by rw [h1, one_mul]

/-- Centered Dirichlet sum `D_L(Δω) = ∑_{t=0}^{L-1} exp(i * Δω * (t - (L - 1)/2))`. -/
noncomputable def centeredDirichlet (L : ℕ) (Δω : ℝ) : ℂ :=
  ∑ t : Fin L, Complex.exp (((Δω * ((t.val : ℝ) - ((L : ℝ) - 1) / 2) : ℝ) : ℂ) * Complex.I)

/-- **Theorem 8 (`centered_diff_cfo_real_holonomy_dichotomy`)**:
On any symmetric centered grid of length `L`, every differential-CFO Dirichlet inner product
is purely real (`Im D_L(Δω) = 0`), forcing the 3-point Bargmann triple `W` to satisfy
`Im W = 0` and hence `{0, π}` phase dichotomy (`W.re > 0 ∨ W.re < 0`) whenever `W ≠ 0`. -/
theorem centered_diff_cfo_real_holonomy_dichotomy (L : ℕ) (Δω01 Δω12 Δω20 : ℝ) :
    let W := centeredDirichlet L Δω01 * centeredDirichlet L Δω12 * centeredDirichlet L Δω20
    (centeredDirichlet L Δω01).im = 0 ∧
    (centeredDirichlet L Δω01).re =
      ∑ t : Fin L, Real.cos (Δω01 * ((t.val : ℝ) - ((L : ℝ) - 1) / 2)) ∧
    W.im = 0 ∧
    (W ≠ 0 → 0 < W.re ∨ W.re < 0) := by
  have hreal : ∀ ω : ℝ, (centeredDirichlet L ω).im = 0 ∧
      (centeredDirichlet L ω).re =
        ∑ t : Fin L, Real.cos (ω * ((t.val : ℝ) - ((L : ℝ) - 1) / 2)) := by
    intro ω
    have hconj : starRingEnd ℂ (centeredDirichlet L ω) = centeredDirichlet L ω := by
      unfold centeredDirichlet
      rw [map_sum]
      refine Finset.sum_bij' (fun t _ => t.rev) (fun t _ => t.rev)
        (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
        (fun t _ => Fin.rev_rev t) (fun t _ => Fin.rev_rev t)
        (fun t _ => ?_)
      rw [conj_exp_mul_I]
      congr 2
      have hv : (t.rev.val : ℝ) = (L : ℝ) - 1 - (t.val : ℝ) := by
        rw [Fin.val_rev, Nat.cast_sub (by omega : t.val + 1 ≤ L), Nat.cast_add, Nat.cast_one]
        ring
      rw [hv]
      ring
    have him : (centeredDirichlet L ω).im = 0 := by
      have h := congrArg Complex.im hconj
      rw [Complex.conj_im] at h
      linarith
    have hre : (centeredDirichlet L ω).re =
        ∑ t : Fin L, Real.cos (ω * ((t.val : ℝ) - ((L : ℝ) - 1) / 2)) := by
      unfold centeredDirichlet
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun t _ => exp_real_mul_I_re _
    exact ⟨him, hre⟩
  dsimp only
  have h01 := hreal Δω01
  have h12 := hreal Δω12
  have h20 := hreal Δω20
  have hW_im :
      (centeredDirichlet L Δω01 * centeredDirichlet L Δω12 * centeredDirichlet L Δω20).im = 0 := by
    simp only [Complex.mul_im, Complex.mul_re, h01.1, h12.1, h20.1]
    ring
  refine ⟨h01.1, h01.2, hW_im, ?_⟩
  intro hne
  by_contra hnot
  have hre0 :
      (centeredDirichlet L Δω01 * centeredDirichlet L Δω12 * centeredDirichlet L Δω20).re = 0 := by
    by_cases hgt : 0 <
        (centeredDirichlet L Δω01 * centeredDirichlet L Δω12 * centeredDirichlet L Δω20).re
    · exact absurd (Or.inl hgt) hnot
    · by_cases hlt :
          (centeredDirichlet L Δω01 * centeredDirichlet L Δω12 * centeredDirichlet L Δω20).re < 0
      · exact absurd (Or.inr hlt) hnot
      · linarith
  exact hne (Complex.ext hre0 hW_im)

/-- **Theorem 9 (`dd_unit_cp0_holonomy_zero`)**:
Unit-modulus real / `ℂℙ⁰` projection forces the imaginary part of the Bargmann triple to `0`;
more generally, for all scalar QPSK hard-sliced symbols `z₀, z₁, z₂ ∈ ℂ`,
`bargmannScalar z₀ z₁ z₂ = (‖z₀‖² ‖z₁‖² ‖z₂‖² : ℝ)` has `Im = 0` identically (and equals `1`
when `Complex.normSq z_k = 1`). -/
theorem dd_unit_cp0_holonomy_zero :
    (∀ z0 z1 z2 : ℂ, z0.im = 0 → z1.im = 0 → z2.im = 0 →
      (bargmannScalar z0 z1 z2).im = 0) ∧
    (∀ z0 z1 z2 : ℂ,
      bargmannScalar z0 z1 z2 =
        ((Complex.normSq z0 * Complex.normSq z1 * Complex.normSq z2 : ℝ) : ℂ) ∧
      (bargmannScalar z0 z1 z2).im = 0 ∧
      (Complex.normSq z0 = 1 → Complex.normSq z1 = 1 → Complex.normSq z2 = 1 →
        bargmannScalar z0 z1 z2 = 1)) := by
  have hgen : ∀ z0 z1 z2 : ℂ,
      bargmannScalar z0 z1 z2 =
        ((Complex.normSq z0 * Complex.normSq z1 * Complex.normSq z2 : ℝ) : ℂ) := by
    intro z0 z1 z2
    unfold bargmannScalar
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.normSq_apply]
      ring
    · simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_im, Complex.normSq_apply]
      ring
  refine ⟨fun z0 z1 z2 _ _ _ => by rw [hgen, Complex.ofReal_im], ?_⟩
  intro z0 z1 z2
  refine ⟨hgen z0 z1 z2, by rw [hgen, Complex.ofReal_im], ?_⟩
  intro h0 h1 h2
  rw [hgen, h0, h1, h2]
  norm_num

/-- Exact 3-block QPSK vector `CURVED(+)` (`v₀=[1,1,1], v₁=[1,i,1], v₂=[1,-1,1], v₃=[1,-i,1]`). -/
def qpsk3BlkPos (k : Fin 4) : Fin 3 → ℂ :=
  match k.val with
  | 0 => fun _ => 1
  | 1 => fun m => if m.val = 1 then Complex.I else 1
  | 2 => fun m => if m.val = 1 then -1 else 1
  | _ => fun m => if m.val = 1 then -Complex.I else 1

/-- Conjugate twin `CURVED(-)` (`v_k⁻ = conj(v_k⁺)`). -/
def qpsk3BlkNeg (k : Fin 4) : Fin 3 → ℂ :=
  fun m => starRingEnd ℂ (qpsk3BlkPos k m)

/-- Triangle Bargmann triple for `ℂ³` vectors under normalized Hermitian inner product `innerL`. -/
noncomputable def qpsk3BlkTriple (v : Fin 4 → Fin 3 → ℂ) (i j k : Fin 4) : ℂ :=
  innerL (v i) (v j) * innerL (v j) (v k) * innerL (v k) (v i)

/-- **Theorem 10 (`qpsk_3blk_pythagorean_witness`)**:
On all four triangles `(0,1,2), (0,1,3), (0,2,3), (1,2,3)` of the un-sliced 3-block QPSK
constellation:
1. `CURVED(+)` gives `W_c = (3 + 4i) / 27` and `CURVED(-)` gives `W_c = (3 - 4i) / 27`;
2. Both preserve identical per-triangle modulus `‖W_c‖ = 5 / 27` (`|W_c(+)| - |W_c(-)| = 0`);
3. Their imaginary parts have exact opposite sign (`+4/27 > 0` vs `-4/27 < 0`);
4. Any `θ ∈ (0, π / 2)` with `cos θ = 3 / 5, sin θ = 4 / 5` satisfies `2 * θ > 1.70 rad`
   (`exp(iθ) = (3 + 4i) / 5`, `cos(2θ) = -7 / 25`, `sin(2θ) = 24 / 25`). -/
theorem qpsk_3blk_pythagorean_witness :
    (∀ (t : Fin 4 × Fin 4 × Fin 4),
      t ∈ ([(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)] : List (Fin 4 × Fin 4 × Fin 4)) →
      qpsk3BlkTriple qpsk3BlkPos t.1 t.2.1 t.2.2 = (3 + 4 * Complex.I) / 27 ∧
      qpsk3BlkTriple qpsk3BlkNeg t.1 t.2.1 t.2.2 = (3 - 4 * Complex.I) / 27 ∧
      ‖qpsk3BlkTriple qpsk3BlkPos t.1 t.2.1 t.2.2‖ = 5 / 27 ∧
      ‖qpsk3BlkTriple qpsk3BlkNeg t.1 t.2.1 t.2.2‖ = 5 / 27 ∧
      (qpsk3BlkTriple qpsk3BlkPos t.1 t.2.1 t.2.2).im = 4 / 27 ∧
      (qpsk3BlkTriple qpsk3BlkNeg t.1 t.2.1 t.2.2).im = -(4 / 27)) ∧
    (∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 → Real.cos θ = 3 / 5 → Real.sin θ = 4 / 5 →
      Complex.exp ((θ : ℂ) * Complex.I) = (3 + 4 * Complex.I) / 5 ∧
      Real.cos (2 * θ) = -(7 / 25) ∧ Real.sin (2 * θ) = 24 / 25 ∧
      (1.70 : ℝ) < 2 * θ) := by
  have hdiv27_re : ∀ z : ℂ, (z / 27).re = z.re / 27 := by
    intro z
    rw [show (z / (27 : ℂ)) = (((27 : ℝ)⁻¹ : ℝ) : ℂ) * z by
      rw [div_eq_inv_mul]; norm_num]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hdiv27_im : ∀ z : ℂ, (z / 27).im = z.im / 27 := by
    intro z
    rw [show (z / (27 : ℂ)) = (((27 : ℝ)⁻¹ : ℝ) : ℂ) * z by
      rw [div_eq_inv_mul]; norm_num]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hnorm_pos : ‖((3 + 4 * Complex.I) / 27 : ℂ)‖ = 5 / 27 := by
    rw [Complex.norm_def, Complex.normSq_apply, hdiv27_re, hdiv27_im]
    have hre : (3 + 4 * Complex.I).re = 3 := by
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]; norm_num
    have him : (3 + 4 * Complex.I).im = 4 := by
      simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]; norm_num
    rw [hre, him]
    have hsq : (3 / 27 : ℝ) * (3 / 27) + (4 / 27) * (4 / 27) = (5 / 27) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hnorm_neg : ‖((3 - 4 * Complex.I) / 27 : ℂ)‖ = 5 / 27 := by
    rw [Complex.norm_def, Complex.normSq_apply, hdiv27_re, hdiv27_im]
    have hre : (3 - 4 * Complex.I).re = 3 := by
      simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]; norm_num
    have him : (3 - 4 * Complex.I).im = -4 := by
      simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]; norm_num
    rw [hre, him]
    have hsq : (3 / 27 : ℝ) * (3 / 27) + (-4 / 27) * (-4 / 27) = (5 / 27) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hconj_ip : ∀ a b : Fin 4,
      innerL (qpsk3BlkNeg a) (qpsk3BlkNeg b) = starRingEnd ℂ (innerL (qpsk3BlkPos a) (qpsk3BlkPos b)) := by
    intro a b
    unfold innerL qpsk3BlkNeg
    rw [map_div₀, map_sum, Complex.conj_ofReal]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul]
  have hpos_val : ∀ (a b c : Fin 4),
      ((a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 1 ∧ c = 3) ∨
       (a = 0 ∧ b = 2 ∧ c = 3) ∨ (a = 1 ∧ b = 2 ∧ c = 3)) →
      qpsk3BlkTriple qpsk3BlkPos a b c = (3 + 4 * Complex.I) / 27 := by
    intro a b c hmem
    unfold qpsk3BlkTriple innerL qpsk3BlkPos
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three];
       apply Complex.ext <;> simp <;> norm_num)
  constructor
  · intro t ht
    have hmem : (t.1 = 0 ∧ t.2.1 = 1 ∧ t.2.2 = 2) ∨ (t.1 = 0 ∧ t.2.1 = 1 ∧ t.2.2 = 3) ∨
        (t.1 = 0 ∧ t.2.1 = 2 ∧ t.2.2 = 3) ∨ (t.1 = 1 ∧ t.2.1 = 2 ∧ t.2.2 = 3) := by
      rcases t with ⟨a, b, c⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at ht
      exact ht
    have hp := hpos_val t.1 t.2.1 t.2.2 hmem
    have hn : qpsk3BlkTriple qpsk3BlkNeg t.1 t.2.1 t.2.2 = (3 - 4 * Complex.I) / 27 := by
      unfold qpsk3BlkTriple
      rw [hconj_ip, hconj_ip, hconj_ip, ← map_mul, ← map_mul]
      change starRingEnd ℂ (qpsk3BlkTriple qpsk3BlkPos t.1 t.2.1 t.2.2) = _
      rw [hp]
      apply Complex.ext <;> simp <;> norm_num
    refine ⟨hp, hn, by rw [hp, hnorm_pos], by rw [hn, hnorm_neg], ?_, ?_⟩
    · rw [hp, hdiv27_im]; simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]; norm_num
    · rw [hn, hdiv27_im]; simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]; norm_num
  · intro θ hθ0 hθpi2 hcos hsin
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
      apply Complex.ext <;> simp <;> norm_num
    · rw [show 2 * θ = θ + θ by ring, Real.cos_add, hcos, hsin]; norm_num
    · rw [show 2 * θ = θ + θ by ring, Real.sin_add, hcos, hsin]; norm_num
    · have h085_lt : (0.85 : ℝ) < Real.pi / 2 := by linarith [pi_bounds_d4.1]
      have hcos085 : (3 / 5 : ℝ) < Real.cos 0.85 := by
        have ht := cos_ge_taylor2 0.85
        linarith
      by_contra hle
      have hanti := cos_antitone_Icc_pi hθ0.le (by linarith) (by linarith [Real.pi_pos])
      linarith

/-- Perturbed `MF` correlation sum with bounded pilot-envelope error `|p[t]|² = 1 + e[t]`. -/
noncomputable def corrSumPerturbed (H : ℕ) (e : Fin (2 * H) → ℝ) (δ : ℝ) (s : ℤ) : ℂ :=
  ∑ t : Fin (2 * H),
    (((1 + e t : ℝ) : ℂ)) * (if t.val < H then (1 : ℂ) else (s : ℂ)) *
      Complex.exp (((-δ * centeredTau H t : ℝ) : ℂ) * Complex.I)

/-- **Theorem 11 (`mf_wrong_branch_isi_perturbed`)**:
For any even window `W = 2 * H ≥ 16`, any `ε_ISI ≥ 0`, and any envelope perturbation
`∀ t, |e t| ≤ ε_ISI`:
1. On the `8W`-FFT grid (`|ν_g - ν₀| ≤ π / (16 * H)`), `‖S_ε(ν_g - ν₀, +1)‖ ≥ (1 - ε_ISI) * mfC0 * W`;
2. Across ALL `δ : ℝ`, `‖S_ε(δ, -1)‖ ≤ (3 / 4 + ε_ISI) * W`;
3. Strict branch separation holds iff `ε_ISI < (mfC0 - 3 / 4) / (1 + mfC0)`, where the exact
   critical threshold satisfies `0.122179 < ε_crit < 0.122180` (rounded: `0.122180`), and the
   adversarial `ℓ₂` lock-in radius `ρ(ε_ISI) = ((1 - ε_ISI) * mfC0 - (3 / 4 + ε_ISI)) / 2 > 0`. -/
theorem mf_wrong_branch_isi_perturbed (H : ℕ) (hH : 8 ≤ H) (e : Fin (2 * H) → ℝ)
    (ε_ISI : ℝ) (_ : 0 ≤ ε_ISI) (he : ∀ t : Fin (2 * H), |e t| ≤ ε_ISI) :
    let ε_crit : ℝ := (mfC0 - 3 / 4) / (1 + mfC0)
    (∀ ν₀ ν_g : ℝ, |ν_g - ν₀| ≤ Real.pi / (16 * (H : ℝ)) →
      (1 - ε_ISI) * mfC0 * (2 * (H : ℝ)) ≤ ‖corrSumPerturbed H e (ν_g - ν₀) 1‖) ∧
    (∀ δ : ℝ, ‖corrSumPerturbed H e δ (-1)‖ ≤ (3 / 4 + ε_ISI) * (2 * (H : ℝ))) ∧
    ((3 / 4 + ε_ISI < (1 - ε_ISI) * mfC0 ↔ ε_ISI < ε_crit) ∧
      (0.122179 : ℝ) < ε_crit ∧ ε_crit < (0.122180 : ℝ) ∧
      (ε_ISI < ε_crit → 0 < ((1 - ε_ISI) * mfC0 - (3 / 4 + ε_ISI)) / 2)) := by
  dsimp only
  rcases mfC0_bounds with ⟨hc_lo, _⟩
  rcases pi_bounds_d4 with ⟨_, hpi_hi⟩
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ν₀ ν_g hgrid
    by_cases hle1 : ε_ISI ≤ 1
    · have hcos_nn : ∀ t : Fin (2 * H), 0 ≤ Real.cos ((ν_g - ν₀) * centeredTau H t) := by
        intro t
        have hdt : |(ν_g - ν₀) * centeredTau H t| ≤ (3.1416 / 16 : ℝ) := by
          rw [abs_mul]
          have h1 : |ν_g - ν₀| * |centeredTau H t| ≤ (Real.pi / (16 * (H : ℝ))) * (H : ℝ) :=
            mul_le_mul hgrid (abs_centeredTau_lt H t).le (abs_nonneg _) (by positivity)
          have h2 : (Real.pi / (16 * (H : ℝ))) * (H : ℝ) = Real.pi / 16 := by
            field_simp [hH_pos.ne']
          linarith
        have hsq : ((ν_g - ν₀) * centeredTau H t) ^ 2 ≤ (3.1416 / 16 : ℝ) ^ 2 := by
          rw [← sq_abs ((ν_g - ν₀) * centeredTau H t)]
          nlinarith [abs_nonneg ((ν_g - ν₀) * centeredTau H t)]
        linarith [cos_ge_taylor2 ((ν_g - ν₀) * centeredTau H t)]
      have hre :
          (corrSumPerturbed H e (ν_g - ν₀) 1).re =
            ∑ t : Fin (2 * H), (1 + e t) * Real.cos ((ν_g - ν₀) * centeredTau H t) := by
        unfold corrSumPerturbed
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hs1 : (if t.val < H then (1 : ℂ) else ((1 : ℤ) : ℂ)) = 1 := by
          by_cases h : t.val < H <;> simp [h]
        rw [hs1, mul_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          exp_real_mul_I_re, show -(ν_g - ν₀) * centeredTau H t = -((ν_g - ν₀) * centeredTau H t) by ring,
          Real.cos_neg]
        ring
      have hsum_lb : (1 - ε_ISI) * mfS0 H (ν_g - ν₀) ≤ (corrSumPerturbed H e (ν_g - ν₀) 1).re := by
        rw [hre]
        unfold mfS0
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t _ => ?_
        have het : 1 - ε_ISI ≤ 1 + e t := by linarith [(abs_le.mp (he t)).1]
        exact mul_le_mul_of_nonneg_right het (hcos_nn t)
      have hs0 := mfS0_lower_bound hH hgrid
      calc (1 - ε_ISI) * mfC0 * (2 * (H : ℝ))
          = (1 - ε_ISI) * (mfC0 * (2 * (H : ℝ))) := by ring
        _ ≤ (1 - ε_ISI) * mfS0 H (ν_g - ν₀) := mul_le_mul_of_nonneg_left hs0 (by linarith)
        _ ≤ (corrSumPerturbed H e (ν_g - ν₀) 1).re := hsum_lb
        _ ≤ ‖corrSumPerturbed H e (ν_g - ν₀) 1‖ := complex_re_le_norm _
    · have hneg : (1 - ε_ISI) * mfC0 * (2 * (H : ℝ)) ≤ 0 := by nlinarith
      exact le_trans hneg (Complex.norm_nonneg _)
  · intro δ
    have hsplit : corrSumPerturbed H e δ (-1) =
        corrSum H δ (-1) +
          ∑ t : Fin (2 * H),
            (e t : ℂ) * (if t.val < H then (1 : ℂ) else ((-1 : ℤ) : ℂ)) *
              Complex.exp (((-δ * centeredTau H t : ℝ) : ℂ) * Complex.I) := by
      unfold corrSumPerturbed corrSum
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Complex.ofReal_add, Complex.ofReal_one]
      ring
    rw [hsplit]
    have herr :
        ‖∑ t : Fin (2 * H),
          (e t : ℂ) * (if t.val < H then (1 : ℂ) else ((-1 : ℤ) : ℂ)) *
            Complex.exp (((-δ * centeredTau H t : ℝ) : ℂ) * Complex.I)‖ ≤
          ε_ISI * (2 * (H : ℝ)) := by
      calc _ ≤ ∑ t : Fin (2 * H),
              ‖(e t : ℂ) * (if t.val < H then (1 : ℂ) else ((-1 : ℤ) : ℂ)) *
                Complex.exp (((-δ * centeredTau H t : ℝ) : ℂ) * Complex.I)‖ :=
            complex_norm_sum_le _ _
        _ ≤ ∑ _ : Fin (2 * H), ε_ISI := by
            refine Finset.sum_le_sum fun t _ => ?_
            rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
              norm_exp_real_mul_I, mul_one]
            have hsign : ‖(if t.val < H then (1 : ℂ) else ((-1 : ℤ) : ℂ))‖ = 1 := by
              by_cases h : t.val < H
              · rw [if_pos h, norm_one]
              · rw [if_neg h, Int.cast_neg, Int.cast_one, norm_neg, norm_one]
            rw [hsign, mul_one]
            exact he t
        _ = ε_ISI * (2 * (H : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_mul, Nat.cast_ofNat]
            ring
    exact le_trans (norm_add_le _ _) (by linarith [wrong_branch_ceil_Icc hH δ, herr])
  · have hpos : 0 < 1 + mfC0 := by linarith
    rw [lt_div_iff₀ hpos]
    constructor <;> intro h <;> linarith
  · have hpos : 0 < 1 + mfC0 := by linarith
    rw [lt_div_iff₀ hpos]; nlinarith
  · have hpos : 0 < 1 + mfC0 := by linarith
    rw [div_lt_iff₀ hpos]; nlinarith
  · intro hlt
    have hpos : 0 < 1 + mfC0 := by linarith
    rw [lt_div_iff₀ hpos] at hlt
    linarith

private lemma bezout_nat_coprime : ∀ (a b : ℕ), Nat.Coprime a b →
    ∃ x y : ℤ, x * (a : ℤ) + y * (b : ℤ) = 1 := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
      intro b hcop
      by_cases ha : a = 0
      · subst ha
        have hb1 : b = 1 := by
          unfold Nat.Coprime at hcop
          rw [Nat.gcd_zero_left] at hcop
          exact hcop
        subst hb1
        exact ⟨0, 1, by norm_num⟩
      · have hmod_lt : b % a < a := Nat.mod_lt b (Nat.pos_of_ne_zero ha)
        have hcop_r : Nat.Coprime (b % a) a := by
          unfold Nat.Coprime at hcop ⊢
          rwa [← Nat.gcd_rec]
        rcases ih (b % a) hmod_lt a hcop_r with ⟨x, y, hxy⟩
        refine ⟨y - x * (b / a : ℕ), x, ?_⟩
        have hdiv : (b : ℤ) = (a : ℤ) * ((b / a : ℕ) : ℤ) + ((b % a : ℕ) : ℤ) := by
          have hd := Nat.div_add_mod b a
          exact_mod_cast hd.symm
        calc (y - x * ((b / a : ℕ) : ℤ)) * (a : ℤ) + x * (b : ℤ)
            = y * (a : ℤ) - x * ((a : ℤ) * ((b / a : ℕ) : ℤ)) +
                x * ((a : ℤ) * ((b / a : ℕ) : ℤ) + ((b % a : ℕ) : ℤ)) := by
              rw [← hdiv]; ring
          _ = x * ((b % a : ℕ) : ℤ) + y * (a : ℤ) := by ring
          _ = 1 := hxy

/-- **Theorem 12 (`dyadic_ladder_unwrapping`)** — **TAG: `HIGH_SNR_ONLY >= 30 dB` for CRT `(256, 255)`!**
1. **Coprime two-lag CRT** (`HIGH_SNR_ONLY >= 30 dB`, since Bézout margin `π / 256 = 0.01227 rad`
   is only `0.20σ` at `0 dB`, `0.62σ` at `10 dB`, `1.96σ` at `20 dB`, reaching `6.20σ` at `30 dB`):
   for any `Nat.Coprime L₁ L₂` and `ν, ν' ∈ [-π, π)`, matching `exp(i * L₁ * ν)` and `exp(i * L₂ * ν)`
   uniquely forces `ν' = ν` (with explicit `(256, 255)` instantiation, `1 * 256 + (-1) * 255 = 1`);
2. **Dyadic lag ladder** `{1, 2, 4, …, 2^m}`: at every doubling step `2^k → 2^(k+1)`, halving the
   ambiguity interval preserves a constant `π / 2` margin (`|2^(k+1) * Δν| < π → |2^k * Δν| < π / 2`),
   and `exp(i * 2^m * Δν) = 1` with `|Δν| < π / 2^m` forces `Δν = 0`. -/
theorem dyadic_ladder_unwrapping :
    (∀ (L₁ L₂ : ℕ), Nat.Coprime L₁ L₂ → ∀ (ν ν' : ℝ),
      (-Real.pi ≤ ν ∧ ν < Real.pi) → (-Real.pi ≤ ν' ∧ ν' < Real.pi) →
      Complex.exp ((((L₁ : ℝ) * ν' : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((((L₁ : ℝ) * ν : ℝ) : ℂ) * Complex.I) →
      Complex.exp ((((L₂ : ℝ) * ν' : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((((L₂ : ℝ) * ν : ℝ) : ℂ) * Complex.I) →
      ν' = ν) ∧
    (Nat.Coprime 256 255 ∧ (1 : ℤ) * 256 + (-1 : ℤ) * 255 = 1 ∧
      ∀ (ν ν' : ℝ), (-Real.pi ≤ ν ∧ ν < Real.pi) → (-Real.pi ≤ ν' ∧ ν' < Real.pi) →
        Complex.exp (((256 * ν' : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((256 * ν : ℝ) : ℂ) * Complex.I) →
        Complex.exp (((255 * ν' : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((255 * ν : ℝ) : ℂ) * Complex.I) →
        ν' = ν) ∧
    (∀ (k : ℕ) (Δν : ℝ),
      (|((2 ^ (k + 1) : ℕ) : ℝ) * Δν| < Real.pi →
        |((2 ^ k : ℕ) : ℝ) * Δν| < Real.pi / 2) ∧
      (|Δν| < Real.pi / ((2 ^ k : ℕ) : ℝ) →
        Complex.exp (((((2 ^ k : ℕ) : ℝ) * Δν : ℝ) : ℂ) * Complex.I) = 1 →
        Δν = 0)) := by
  have hcrt : ∀ (L₁ L₂ : ℕ), Nat.Coprime L₁ L₂ → ∀ (ν ν' : ℝ),
      (-Real.pi ≤ ν ∧ ν < Real.pi) → (-Real.pi ≤ ν' ∧ ν' < Real.pi) →
      Complex.exp ((((L₁ : ℝ) * ν' : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((((L₁ : ℝ) * ν : ℝ) : ℂ) * Complex.I) →
      Complex.exp ((((L₂ : ℝ) * ν' : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((((L₂ : ℝ) * ν : ℝ) : ℂ) * Complex.I) →
      ν' = ν := by
    intro L₁ L₂ hcop ν ν' hν hν' h1 h2
    rcases (exp_real_mul_I_eq_exp_iff ((L₁ : ℝ) * ν') ((L₁ : ℝ) * ν)).mp h1 with ⟨k₁, hk₁⟩
    rcases (exp_real_mul_I_eq_exp_iff ((L₂ : ℝ) * ν') ((L₂ : ℝ) * ν)).mp h2 with ⟨k₂, hk₂⟩
    rcases bezout_nat_coprime L₁ L₂ hcop with ⟨a, b, hab⟩
    have hab_r : (a : ℝ) * (L₁ : ℝ) + (b : ℝ) * (L₂ : ℝ) = 1 := by exact_mod_cast hab
    have hdiff : ν' - ν = ((a * k₁ + b * k₂ : ℤ) : ℝ) * (2 * Real.pi) := by
      have hL1 : (L₁ : ℝ) * (ν' - ν) = (k₁ : ℝ) * (2 * Real.pi) := by linarith
      have hL2 : (L₂ : ℝ) * (ν' - ν) = (k₂ : ℝ) * (2 * Real.pi) := by linarith
      calc ν' - ν = ((a : ℝ) * (L₁ : ℝ) + (b : ℝ) * (L₂ : ℝ)) * (ν' - ν) := by rw [hab_r, one_mul]
        _ = (a : ℝ) * ((L₁ : ℝ) * (ν' - ν)) + (b : ℝ) * ((L₂ : ℝ) * (ν' - ν)) := by ring
        _ = (a : ℝ) * ((k₁ : ℝ) * (2 * Real.pi)) + (b : ℝ) * ((k₂ : ℝ) * (2 * Real.pi)) := by
            rw [hL1, hL2]
        _ = ((a * k₁ + b * k₂ : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    have h2pi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
    set m : ℤ := a * k₁ + b * k₂
    have hm_gt : (-1 : ℝ) < (m : ℝ) := by nlinarith [hν.1, hν.2, hν'.1, hν'.2]
    have hm_lt : (m : ℝ) < (1 : ℝ) := by nlinarith [hν.1, hν.2, hν'.1, hν'.2]
    have hmi1 : (-1 : ℤ) < m := by exact_mod_cast hm_gt
    have hmi2 : m < (1 : ℤ) := by exact_mod_cast hm_lt
    have hm0 : m = 0 := by omega
    rw [hm0, Int.cast_zero, zero_mul] at hdiff
    linarith
  refine ⟨hcrt, ⟨by decide, by norm_num, fun ν ν' hν hν' h1 h2 =>
    hcrt 256 255 (by decide) ν ν' hν hν'
      (by rwa [show ((256 : ℕ) : ℝ) = (256 : ℝ) by norm_num])
      (by rwa [show ((255 : ℕ) : ℝ) = (255 : ℝ) by norm_num])⟩, ?_⟩
  intro k Δν
  constructor
  · intro hlt
    have hpow : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
      rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
    rw [hpow, mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hlt
    linarith
  · intro hlt hexp
    rcases (exp_real_mul_I_eq_one_iff (((2 ^ k : ℕ) : ℝ) * Δν)).mp hexp with ⟨m, hm⟩
    have hpow_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_pos (by omega : 0 < 2) (n := k)
    have habs : |((2 ^ k : ℕ) : ℝ) * Δν| < Real.pi := by
      rw [abs_mul, abs_of_pos hpow_pos]
      have hm' := (lt_div_iff₀ hpow_pos).mp hlt
      linarith
    rw [hm, abs_mul, abs_of_pos (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)] at habs
    have hmk : |(m : ℝ)| < 1 / 2 := by nlinarith [Real.pi_pos]
    have hm0 : m = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by
        have hnat : 1 ≤ m.natAbs := Nat.pos_of_ne_zero (by omega)
        have hcast : (m.natAbs : ℝ) = |(m : ℝ)| := by
          by_cases hnn : 0 ≤ m
          · rw [show m = (m.natAbs : ℤ) by omega, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
          · rw [show m = -((m.natAbs : ℤ)) by omega, Int.cast_neg, Int.cast_natCast, abs_neg,
              abs_of_nonneg (Nat.cast_nonneg _)]
        rw [← hcast]; exact_mod_cast hnat
      linarith
    rw [hm0, Int.cast_zero, zero_mul] at hm
    have h0 := mul_eq_zero.mp hm
    exact h0.resolve_left hpow_pos.ne'

/-- **Theorem 13 (`q4_aliasing_and_aligned_start_blinding`)**:
1. `exp(i * 2π) = 1` blinds step-2 phase differences at `ω = π`;
2. `Q4` 4th-power observations are invariant under `ω ↦ ω + k * π / 2` for all `k : ℤ`;
3. Whenever `4 ∣ st`, `exp(i * k * (π / 2) * st) = 1` identically (blinding all aligned starts
   `(512, 2048, 3584, 5632)`, including `ω = 1.0π → ω̂ = 0.000`);
4. On `shifted_by_i` starts `(512, 2049, 3586, 5635)`, `k = -1` produces 4 distinct 4th-roots
   of unity `(1, -i, -1, i)` and `k = -2` separates `512` (`+1`) from `2049` (`-1`). -/
theorem q4_aliasing_and_aligned_start_blinding :
    (Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 ∧
      ∀ t : ℕ,
        Complex.exp (((Real.pi * ((t + 2 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)) ∧
    (∀ (ω : ℝ) (k : ℤ) (st : ℕ),
      Complex.exp (((4 * (ω + (k : ℝ) * (Real.pi / 2)) * (st : ℝ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((4 * ω * (st : ℝ) : ℝ) : ℂ) * Complex.I) ∧
      (4 ∣ st → Complex.exp ((((k : ℝ) * (Real.pi / 2) * (st : ℝ) : ℝ) : ℂ) * Complex.I) = 1)) ∧
    ((4 ∣ 512 ∧ 4 ∣ 2048 ∧ 4 ∣ 3584 ∧ 4 ∣ 5632) ∧
      (512 % 4 = 0 ∧ 2049 % 4 = 1 ∧ 3586 % 4 = 2 ∧ 5635 % 4 = 3) ∧
      Complex.exp ((((-1 : ℝ) * (Real.pi / 2) * 512 : ℝ) : ℂ) * Complex.I) = 1 ∧
      Complex.exp ((((-1 : ℝ) * (Real.pi / 2) * 2049 : ℝ) : ℂ) * Complex.I) = -Complex.I ∧
      Complex.exp ((((-1 : ℝ) * (Real.pi / 2) * 3586 : ℝ) : ℂ) * Complex.I) = -1 ∧
      Complex.exp ((((-1 : ℝ) * (Real.pi / 2) * 5635 : ℝ) : ℂ) * Complex.I) = Complex.I ∧
      Complex.exp ((((-2 : ℝ) * (Real.pi / 2) * 512 : ℝ) : ℂ) * Complex.I) = 1 ∧
      Complex.exp ((((-2 : ℝ) * (Real.pi / 2) * 2049 : ℝ) : ℂ) * Complex.I) = -1) := by
  have hexp_half : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    apply Complex.ext <;> simp
  refine ⟨⟨exp_two_pi_mul_I, ?_⟩, ?_, ?_⟩
  · intro t
    have harg : Real.pi * ((t + 2 : ℕ) : ℝ) = Real.pi * (t : ℝ) + 2 * Real.pi := by
      rw [Nat.cast_add, Nat.cast_ofNat]; ring
    rw [harg, Complex.ofReal_add, add_mul, Complex.exp_add, exp_two_pi_mul_I, mul_one]
  · intro ω k st
    constructor
    · have harg : 4 * (ω + (k : ℝ) * (Real.pi / 2)) * (st : ℝ) =
          4 * ω * (st : ℝ) + ((k * (st : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [harg, Complex.ofReal_add, add_mul, Complex.exp_add, exp_int_two_pi_mul_I, mul_one]
    · rintro ⟨m, rfl⟩
      have harg : (k : ℝ) * (Real.pi / 2) * ((4 * m : ℕ) : ℝ) =
          ((k * (m : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [harg]
      exact exp_int_two_pi_mul_I (k * (m : ℤ))
  · refine ⟨⟨by decide, by decide, by decide, by decide⟩,
      ⟨by decide, by decide, by decide, by decide⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h : ((-1 : ℝ) * (Real.pi / 2) * 512 : ℝ) = ((-128 : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [h]; exact exp_int_two_pi_mul_I (-128)
    · have h : ((-1 : ℝ) * (Real.pi / 2) * 2049 : ℝ) =
          ((-512 : ℤ) : ℝ) * (2 * Real.pi) + (-(Real.pi / 2)) := by
        push_cast; ring
      rw [h, Complex.ofReal_add, add_mul, Complex.exp_add, exp_int_two_pi_mul_I (-512),
        one_mul, hexp_half]
    · have h : ((-1 : ℝ) * (Real.pi / 2) * 3586 : ℝ) =
          ((-897 : ℤ) : ℝ) * (2 * Real.pi) + Real.pi := by
        push_cast; ring
      rw [h, Complex.ofReal_add, add_mul, Complex.exp_add, exp_int_two_pi_mul_I (-897),
        one_mul, Complex.exp_pi_mul_I]
    · have h : ((-1 : ℝ) * (Real.pi / 2) * 5635 : ℝ) =
          ((-1409 : ℤ) : ℝ) * (2 * Real.pi) + Real.pi / 2 := by
        push_cast; ring
      rw [h, Complex.ofReal_add, add_mul, Complex.exp_add, exp_int_two_pi_mul_I (-1409), one_mul,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      apply Complex.ext <;> simp
    · have h : ((-2 : ℝ) * (Real.pi / 2) * 512 : ℝ) = ((-256 : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [h]; exact exp_int_two_pi_mul_I (-256)
    · have h : ((-2 : ℝ) * (Real.pi / 2) * 2049 : ℝ) =
          ((-1025 : ℤ) : ℝ) * (2 * Real.pi) + Real.pi := by
        push_cast; ring
      rw [h, Complex.ofReal_add, add_mul, Complex.exp_add, exp_int_two_pi_mul_I (-1025),
        one_mul, Complex.exp_pi_mul_I]

/-- Explicit enumeration of all 24 permutations `(u, v, w, z)` of `Fin 4`. -/
def s4Perms : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1), (0, 3, 1, 2), (0, 3, 2, 1),
   (1, 0, 2, 3), (1, 0, 3, 2), (1, 2, 0, 3), (1, 2, 3, 0), (1, 3, 0, 2), (1, 3, 2, 0),
   (2, 0, 1, 3), (2, 0, 3, 1), (2, 1, 0, 3), (2, 1, 3, 0), (2, 3, 0, 1), (2, 3, 1, 0),
   (3, 0, 1, 2), (3, 0, 2, 1), (3, 1, 0, 2), (3, 1, 2, 0), (3, 2, 0, 1), (3, 2, 1, 0)]

/-- `2-neg / 2-pos` CFO sign assignment on `Fin 4`: `(-1, -1, +1, +1)`. -/
def twoNegTwoPosSign (i : Fin 4) : ℤ :=
  if i.val < 2 then -1 else 1

/-- Normalized directed edge shift `d(a, b) = (s b - s a) / 2 ∈ {-1, 0, +1}`. -/
def edgeShiftSign (a b : Fin 4) : ℤ :=
  (twoNegTwoPosSign b - twoNegTwoPosSign a) / 2

/-- **Theorem 14 (`s4_two_neg_two_pos_cfo_pairing_law`)**:
Enumerating all `24` `S₄` permutations under `2-neg / 2-pos` CFO shifts:
1. `s4Perms` has exact length `24`, zero duplicates, and every element is pairwise distinct;
2. `four_distinct` (`(u→v, w→z)`): `(8, 0, 8, 8) / 24` = `(same_same, mixed, cross_same, cross_opp)`
   — proving the exact **`8 / 24 = 1 / 3`** strict pairing floor (and `16 / 24 = 2 / 3` accidental
   sum cancellation `d₁ + d₂ = 0`);
3. `shared_node` (`(u→v, u→w)`): `(0, 16, 8, 0) / 24` — proving deterministic `0 / 24` exact
   recovery on `B2_COMP`;
4. `B1 / AB` sign-preservation: for all `0 < g < 2π`, `sin(g / 2) > 0`, `cos(g / 4) > 0`, and
   `sin(g / 2) * cos(g / 4) > 0` (at `g = 4`, `cos 1 > 0`). -/
theorem s4_two_neg_two_pos_cfo_pairing_law :
    (s4Perms.length = 24 ∧ s4Perms.Nodup ∧
      ∀ t ∈ s4Perms, FourDistinct t.1 t.2.1 t.2.2.1 t.2.2.2) ∧
    (s4Perms.countP (fun t =>
      let d1 := edgeShiftSign t.1 t.2.1
      let d2 := edgeShiftSign t.2.2.1 t.2.2.2
      d1 == 0 && d2 == 0) = 8 ∧
     s4Perms.countP (fun t =>
      let d1 := edgeShiftSign t.1 t.2.1
      let d2 := edgeShiftSign t.2.2.1 t.2.2.2
      (d1 == 0) != (d2 == 0)) = 0 ∧
     s4Perms.countP (fun t =>
      let d1 := edgeShiftSign t.1 t.2.1
      let d2 := edgeShiftSign t.2.2.1 t.2.2.2
      d1 != 0 && d2 != 0 && d1 == d2) = 8 ∧
     s4Perms.countP (fun t =>
      let d1 := edgeShiftSign t.1 t.2.1
      let d2 := edgeShiftSign t.2.2.1 t.2.2.2
      d1 != 0 && d2 != 0 && d1 != d2) = 8 ∧
     ((8 : ℝ) / 24 = 1 / 3)) ∧
    (s4Perms.countP (fun t =>
      let d1 := edgeShiftSign t.1 t.2.1
      let d2 := edgeShiftSign t.1 t.2.2.1
      d1 == 0 && d2 == 0) = 0 ∧
     s4Perms.countP (fun t =>
      let d1 := edgeShiftSign t.1 t.2.1
      let d2 := edgeShiftSign t.1 t.2.2.1
      (d1 == 0) != (d2 == 0)) = 16 ∧
     s4Perms.countP (fun t =>
      let d1 := edgeShiftSign t.1 t.2.1
      let d2 := edgeShiftSign t.1 t.2.2.1
      d1 != 0 && d2 != 0 && d1 == d2) = 8 ∧
     s4Perms.countP (fun t =>
      let d1 := edgeShiftSign t.1 t.2.1
      let d2 := edgeShiftSign t.1 t.2.2.1
      d1 != 0 && d2 != 0 && d1 != d2) = 0) ∧
    (∀ g : ℝ, 0 < g → g < 2 * Real.pi →
      0 < Real.sin (g / 2) ∧ 0 < Real.cos (g / 4) ∧
      0 < Real.sin (g / 2) * Real.cos (g / 4)) := by
  refine ⟨⟨by decide, by decide, ?_⟩,
    ⟨by decide, by decide, by decide, by decide, by norm_num⟩,
    ⟨by decide, by decide, by decide, by decide⟩, ?_⟩
  · intro t ht
    have hchk : s4Perms.all (fun x =>
        (x.1 != x.2.1) && (x.1 != x.2.2.1) && (x.1 != x.2.2.2) &&
        (x.2.1 != x.2.2.1) && (x.2.1 != x.2.2.2) && (x.2.2.1 != x.2.2.2)) = true := by decide
    have h := List.all_eq_true.mp hchk t ht
    unfold FourDistinct
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · intro g hg0 hg2pi
    have hs : 0 < Real.sin (g / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hc : 0 < Real.cos (g / 4) := by
      have hrew : Real.cos (g / 4) = Real.sin (Real.pi / 2 - g / 4) := by
        rw [Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
      rw [hrew]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    exact ⟨hs, hc, mul_pos hs hc⟩

/-- Total variation distance `d_TV(p, q) = (1/2) * ∑_a |p a - q a|` on finite type `Y`. -/
noncomputable def tvDist {Y : Type*} [Fintype Y] (p q : Y → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : Y, |p a - q a|

/-- **Proposition 1 (`deterministic_frontend_host_prop1`)**:
Demoted companion proposition complementing frozen `Stage22_CFO_NonDeg.deterministic_frontend_host_bound`
(`22B-5`):
1. Under `ε`-faithfulness on the disagreement set `D = {ω ∈ s | T_E ω ≠ T_* ω}` and
   `η`-coboundary vulnerability on `D`, exact lower and upper bounds hold:
   `d * (1 - ε - η) ≤ empAcc(H ∘ T_*) - empAcc(H ∘ T_E) ≤ d` (`d = |D| / |s|`);
2. On any constant host `H q t₁ = H q t₂`, realized difference is identically `0` (`γ_host = 0`);
3. Stochastic / BF16 coupling bound with total-variation distance `tvDist`:
   `|∑ w (p_E(y) - p_*(y))| ≤ weightedDisagree + ∑_{T_E = T_*} w * tvDist(p_E, p_*)`;
4. Same-page dual `FourDistinct` parity coupling: `s₁ ≡ s₂ (mod 2)` identically on `ℤ₄⁴`. -/
theorem deterministic_frontend_host_prop1 :
    (∀ {Ω Q T Y : Type*} [DecidableEq T] [DecidableEq Y]
      (s : Finset Ω) (H : Q → T → Y) (q : Ω → Q) (T_E T_star : Ω → T) (y : Ω → Y)
      (ε η : ℝ),
      let D := s.filter (fun ω => T_E ω ≠ T_star ω)
      let acc := fun (T' : Ω → T) =>
        ((s.filter (fun ω => H (q ω) (T' ω) = y ω)).card : ℝ) / (s.card : ℝ)
      let d := (D.card : ℝ) / (s.card : ℝ)
      (((D.filter (fun ω => H (q ω) (T_star ω) ≠ y ω)).card : ℝ) ≤ ε * (D.card : ℝ)) →
      (((D.filter (fun ω => H (q ω) (T_E ω) = y ω)).card : ℝ) ≤ η * (D.card : ℝ)) →
      d * (1 - ε - η) ≤ acc T_star - acc T_E ∧ acc T_star - acc T_E ≤ d) ∧
    (∀ {Ω Q T Y : Type*} [DecidableEq Y]
      (s : Finset Ω) (H : Q → T → Y) (q : Ω → Q) (T_E T_star : Ω → T) (y : Ω → Y),
      (∀ (q0 : Q) (t1 t2 : T), H q0 t1 = H q0 t2) →
      ((s.filter (fun ω => H (q ω) (T_star ω) = y ω)).card : ℝ) / (s.card : ℝ) -
        ((s.filter (fun ω => H (q ω) (T_E ω) = y ω)).card : ℝ) / (s.card : ℝ) = 0) ∧
    (∀ {Ω T Y : Type*} [DecidableEq T] [Fintype Y] [DecidableEq Y]
      (s : Finset Ω) (w : Ω → ℝ) (T_E T_star : Ω → T) (p_E p_star : Ω → Y → ℝ) (y : Ω → Y),
      (∀ ω ∈ s, 0 ≤ w ω) →
      (∀ ω ∈ s, (∀ a : Y, 0 ≤ p_E ω a ∧ 0 ≤ p_star ω a) ∧
        (∑ a : Y, p_E ω a) = 1 ∧ (∑ a : Y, p_star ω a) = 1) →
      |(∑ ω ∈ s, w ω * p_E ω (y ω)) - (∑ ω ∈ s, w ω * p_star ω (y ω))| ≤
        (∑ ω ∈ s, if T_E ω ≠ T_star ω then w ω else 0) +
        (∑ ω ∈ s, if T_E ω = T_star ω then w ω * tvDist (p_E ω) (p_star ω) else 0)) ∧
    (∀ (p : Fin 4 → Fin 4) (u1 v1 w1 z1 u2 v2 w2 z2 : Fin 4),
      FourDistinct u1 v1 w1 z1 → FourDistinct u2 v2 w2 z2 →
      (z4Add (edgeZ4 p u1 v1) (edgeZ4 p w1 z1)).val % 2 =
        (z4Add (edgeZ4 p u2 v2) (edgeZ4 p w2 z2)).val % 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ s H q T_E T_star y ε η D acc d hε hη
    dsimp only [D, acc, d] at hε hη ⊢
    have hdiff_eq :
        ((s.filter (fun ω => H (q ω) (T_star ω) = y ω)).card : ℝ) -
          ((s.filter (fun ω => H (q ω) (T_E ω) = y ω)).card : ℝ) =
        (((s.filter (fun ω => T_E ω ≠ T_star ω)).filter (fun ω => H (q ω) (T_star ω) = y ω)).card : ℝ) -
          (((s.filter (fun ω => T_E ω ≠ T_star ω)).filter (fun ω => H (q ω) (T_E ω) = y ω)).card : ℝ) := by
      have hsum : ∀ (P : _ → Prop) [DecidablePred P],
          ((s.filter P).card : ℝ) =
            ∑ ω ∈ s, if P ω then (1 : ℝ) else 0 := by
        intro P _
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun ω _ => by by_cases h : P ω <;> simp [h]
      rw [hsum, hsum, ← Finset.sum_sub_distrib]
      have hsplit : ∀ (P : _ → Prop) [DecidablePred P],
          (((s.filter (fun ω => T_E ω ≠ T_star ω)).filter P).card : ℝ) =
            ∑ ω ∈ s, if T_E ω ≠ T_star ω then (if P ω then (1 : ℝ) else 0) else 0 := by
        intro P _
        rw [Finset.filter_filter, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hd : T_E ω ≠ T_star ω <;> by_cases hp : P ω <;> simp [hd, hp]
      rw [hsplit, hsplit, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hd : T_E ω ≠ T_star ω
      · simp [hd]
      · have heq : T_E ω = T_star ω := not_ne_iff.mp hd
        simp [heq]
    have hpart_star :
        (((s.filter (fun ω => T_E ω ≠ T_star ω)).filter (fun ω => H (q ω) (T_star ω) = y ω)).card : ℝ) +
        (((s.filter (fun ω => T_E ω ≠ T_star ω)).filter (fun ω => H (q ω) (T_star ω) ≠ y ω)).card : ℝ) =
        ((s.filter (fun ω => T_E ω ≠ T_star ω)).card : ℝ) := by
      have hnat :
          ((s.filter (fun ω => T_E ω ≠ T_star ω)).filter (fun ω => H (q ω) (T_star ω) = y ω)).card +
          ((s.filter (fun ω => T_E ω ≠ T_star ω)).filter (fun ω => H (q ω) (T_star ω) ≠ y ω)).card =
          (s.filter (fun ω => T_E ω ≠ T_star ω)).card := by
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        have hs1 :
            (∑ ω ∈ s.filter (fun ω => T_E ω ≠ T_star ω),
              ((if H (q ω) (T_star ω) = y ω then (1 : ℕ) else 0) +
                (if H (q ω) (T_star ω) ≠ y ω then 1 else 0))) =
            ∑ _ ∈ s.filter (fun ω => T_E ω ≠ T_star ω), (1 : ℕ) :=
          Finset.sum_congr rfl fun ω _ => by
            by_cases h : H (q ω) (T_star ω) = y ω <;> simp [h]
        rw [hs1, Finset.sum_const, smul_eq_mul, mul_one]
      exact_mod_cast hnat
    have hnum_lo :
        ((s.filter (fun ω => T_E ω ≠ T_star ω)).card : ℝ) * (1 - ε - η) ≤
          ((s.filter (fun ω => H (q ω) (T_star ω) = y ω)).card : ℝ) -
          ((s.filter (fun ω => H (q ω) (T_E ω) = y ω)).card : ℝ) := by
      linarith
    have hnum_hi :
        ((s.filter (fun ω => H (q ω) (T_star ω) = y ω)).card : ℝ) -
          ((s.filter (fun ω => H (q ω) (T_E ω) = y ω)).card : ℝ) ≤
        ((s.filter (fun ω => T_E ω ≠ T_star ω)).card : ℝ) := by
      have hnn : (0 : ℝ) ≤
          (((s.filter (fun ω => T_E ω ≠ T_star ω)).filter (fun ω => H (q ω) (T_E ω) = y ω)).card : ℝ) :=
        Nat.cast_nonneg _
      have hnn' : (0 : ℝ) ≤
          (((s.filter (fun ω => T_E ω ≠ T_star ω)).filter (fun ω => H (q ω) (T_star ω) ≠ y ω)).card : ℝ) :=
        Nat.cast_nonneg _
      linarith
    have hc_nn : (0 : ℝ) ≤ (s.card : ℝ) := Nat.cast_nonneg s.card
    constructor
    · rw [← sub_div]
      calc ((s.filter (fun ω => T_E ω ≠ T_star ω)).card : ℝ) / (s.card : ℝ) * (1 - ε - η)
          = (((s.filter (fun ω => T_E ω ≠ T_star ω)).card : ℝ) * (1 - ε - η)) / (s.card : ℝ) := by
            ring
        _ ≤ _ := div_le_div_of_nonneg_right hnum_lo hc_nn
    · rw [← sub_div]
      exact div_le_div_of_nonneg_right hnum_hi hc_nn
  · intro _ _ _ _ _ s H q T_E T_star y hconst
    have hfilt : s.filter (fun ω => H (q ω) (T_star ω) = y ω) =
        s.filter (fun ω => H (q ω) (T_E ω) = y ω) := by
      refine Finset.filter_congr fun ω _ => ?_
      rw [hconst (q ω) (T_star ω) (T_E ω)]
    rw [hfilt, sub_self]
  · intro _ _ _ _ _ _ s w T_E T_star p_E p_star y hnn hdist
    have hpoint_tv : ∀ (p q : Y → ℝ) (y0 : Y),
        (∑ a : Y, p a) = 1 → (∑ a : Y, q a) = 1 →
        |p y0 - q y0| ≤ tvDist p q := by
      intro p q y0 hp hq
      have hsum0 : (∑ a : Y, (p a - q a)) = 0 := by
        rw [Finset.sum_sub_distrib, hp, hq, sub_self]
      have hrest : (∑ a ∈ Finset.univ.erase y0, (p a - q a)) = -(p y0 - q y0) := by
        have h := Finset.add_sum_erase Finset.univ (fun a : Y => p a - q a) (Finset.mem_univ y0)
        linarith
      have hrest_le : |p y0 - q y0| ≤ ∑ a ∈ Finset.univ.erase y0, |p a - q a| := by
        rw [← abs_neg, ← hrest]
        exact Finset.abs_sum_le_sum_abs _ _
      have htot : |p y0 - q y0| + ∑ a ∈ Finset.univ.erase y0, |p a - q a| =
          ∑ a : Y, |p a - q a| :=
        Finset.add_sum_erase Finset.univ (fun a : Y => |p a - q a|) (Finset.mem_univ y0)
      unfold tvDist
      linarith
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    calc |∑ ω ∈ s, (w ω * p_E ω (y ω) - w ω * p_star ω (y ω))|
        ≤ ∑ ω ∈ s, |w ω * p_E ω (y ω) - w ω * p_star ω (y ω)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ω ∈ s, ((if T_E ω ≠ T_star ω then w ω else 0) +
            (if T_E ω = T_star ω then w ω * tvDist (p_E ω) (p_star ω) else 0)) := by
          refine Finset.sum_le_sum fun ω hω => ?_
          have hw := hnn ω hω
          rcases hdist ω hω with ⟨hnn_pq, hsum_p, hsum_q⟩
          have hfac : |w ω * p_E ω (y ω) - w ω * p_star ω (y ω)| =
              w ω * |p_E ω (y ω) - p_star ω (y ω)| := by
            rw [← mul_sub, abs_mul, abs_of_nonneg hw]
          rw [hfac]
          by_cases heq : T_E ω = T_star ω
          · rw [if_neg (not_not_intro heq), if_pos heq, zero_add]
            exact mul_le_mul_of_nonneg_left (hpoint_tv _ _ (y ω) hsum_p hsum_q) hw
          · rw [if_pos heq, if_neg heq, add_zero]
            have hp_le1 : p_E ω (y ω) ≤ 1 := by
              have hle := Finset.single_le_sum (fun a _ => (hnn_pq a).1) (Finset.mem_univ (y ω))
              linarith
            have hq_le1 : p_star ω (y ω) ≤ 1 := by
              have hle := Finset.single_le_sum (fun a _ => (hnn_pq a).2) (Finset.mem_univ (y ω))
              linarith
            have h1 : |p_E ω (y ω) - p_star ω (y ω)| ≤ 1 :=
              abs_le.mpr ⟨by linarith [(hnn_pq (y ω)).1], by linarith [(hnn_pq (y ω)).2]⟩
            nlinarith
  · intro p u1 v1 w1 z1 u2 v2 w2 z2 hfd1 hfd2
    have hpar_all : ∀ (u v w z : Fin 4), FourDistinct u v w z →
        (z4Add (edgeZ4 p u v) (edgeZ4 p w z)).val % 2 =
          ((p 0).val + (p 1).val + (p 2).val + (p 3).val) % 2 := by
      intro u v w z hfd
      have hfd' : (u.val ≠ v.val) ∧ (u.val ≠ w.val) ∧ (u.val ≠ z.val) ∧
          (v.val ≠ w.val) ∧ (v.val ≠ z.val) ∧ (w.val ≠ z.val) := by
        rcases hfd with ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨fun h => h1 (Fin.ext h), fun h => h2 (Fin.ext h), fun h => h3 (Fin.ext h),
          fun h => h4 (Fin.ext h), fun h => h5 (Fin.ext h), fun h => h6 (Fin.ext h)⟩
      unfold edgeZ4 z4Sub z4Add z4Neg
      dsimp only
      have hsum_mod :
          (p u).val + (p v).val + (p w).val + (p z).val =
            (p 0).val + (p 1).val + (p 2).val + (p 3).val := by
        fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases z <;>
          first | omega | (exfalso; omega)
      have hu := (p u).isLt; have hv := (p v).isLt
      have hw := (p w).isLt; have hz := (p z).isLt
      omega
    rw [hpar_all u1 v1 w1 z1 hfd1, hpar_all u2 v2 w2 z2 hfd2]

/-! ## Strict 1:1 Transitive Kernel Axiom Audit -/

#print axioms two_half_complex_alias_iff
#print axioms wrapped_phase_zero_slip_margin
#print axioms full_burst_mf_global_identifiability
#print axioms mf_8w_grid_branch_margin_and_concavity
#print axioms b2_ksubset_component_homomorphism
#print axioms discrete_coboundary_blindness
#print axioms em2_k4_holonomy_contraction_factor
#print axioms unitary_cfo_bargmann_invariance
#print axioms centered_diff_cfo_real_holonomy_dichotomy
#print axioms dd_unit_cp0_holonomy_zero
#print axioms qpsk_3blk_pythagorean_witness
#print axioms mf_wrong_branch_isi_perturbed
#print axioms dyadic_ladder_unwrapping
#print axioms q4_aliasing_and_aligned_start_blinding
#print axioms s4_two_neg_two_pos_cfo_pairing_law
#print axioms deterministic_frontend_host_prop1

end Stage22_CFO_Unwrap
