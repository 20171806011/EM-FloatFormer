import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Machine-Checked Kernels for Uncut Raw-IQ Asynchronous Discovery

Formalizes 14 substantive algebraic, trigonometric, probabilistic, minimax,
complexity, and CRLB theorems underlying Theorem 1(a), Theorem 1(b), Theorem 2(a),
and Theorem 2(b) in `THEORY.md`.
-/

namespace UncutDiscovery

open scoped BigOperators

/-! ### Private auxiliary helpers -/

private lemma norm_sq_exp_mul_I_sub_one (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hexp, Complex.sq_norm, Complex.normSq_apply]
  have hre : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I - 1).re = Real.cos θ - 1 := by
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, mul_zero, mul_one, sub_zero, add_zero]
  have him : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I - 1).im = Real.sin θ := by
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_im, mul_zero, mul_one, zero_add, add_zero, sub_zero]
  rw [hre, him]
  have hsc1 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hsc2 : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
  have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rwa [h2] at h
  nlinarith

private lemma quadratic_le_exp_nonneg {u : ℝ} (hu : 0 ≤ u) :
    1 + u + u ^ 2 / 2 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma centered_time_sum_squares (L : ℕ) :
    12 * ∑ ℓ ∈ Finset.range L, ((ℓ : ℝ) - ((L : ℝ) - 1) / 2) ^ 2 =
      (L : ℝ) * ((L : ℝ) ^ 2 - 1) := by
  induction L with
  | zero => simp
  | succ n ih =>
    have hshift :
        ∑ ℓ ∈ Finset.range n, ((ℓ : ℝ) - ((n : ℝ) + 1 - 1) / 2) ^ 2 =
          (∑ ℓ ∈ Finset.range n, ((ℓ : ℝ) - ((n : ℝ) - 1) / 2) ^ 2)
          - (∑ ℓ ∈ Finset.range n, ((ℓ : ℝ) - ((n : ℝ) - 1) / 2))
          + (n : ℝ) / 4 := by
      have hterm : ∀ ℓ ∈ Finset.range n,
          ((ℓ : ℝ) - ((n : ℝ) + 1 - 1) / 2) ^ 2 =
            ((ℓ : ℝ) - ((n : ℝ) - 1) / 2) ^ 2
            - ((ℓ : ℝ) - ((n : ℝ) - 1) / 2) + 1 / 4 := by
        intro ℓ _; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have hmean : ∑ ℓ ∈ Finset.range n, ((ℓ : ℝ) - ((n : ℝ) - 1) / 2) = 0 := by
      clear ih hshift
      induction n with
      | zero => simp
      | succ k hk =>
        rw [Finset.sum_range_succ]
        have hstep : ∑ ℓ ∈ Finset.range k, ((ℓ : ℝ) - (((k : ℝ) + 1) - 1) / 2) =
            (∑ ℓ ∈ Finset.range k, ((ℓ : ℝ) - ((k : ℝ) - 1) / 2)) - (k : ℝ) / 2 := by
          have ht : ∀ ℓ ∈ Finset.range k,
              ((ℓ : ℝ) - (((k : ℝ) + 1) - 1) / 2) =
                ((ℓ : ℝ) - ((k : ℝ) - 1) / 2) - 1 / 2 := by
            intro ℓ _; ring
          rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib]
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
        push_cast
        rw [hstep, hk]
        ring
    rw [Finset.sum_range_succ]
    push_cast
    rw [hshift, hmean]
    linarith

/-! ### 14 Substantive Theorems -/

/-- **Theorem 1 (Geometric phasor identity).** Exact closed-form algebraic identity
underlying the normalized Dirichlet kernel `D_L(ω)`. -/
theorem geom_sum_phasor_identity (z : ℂ) (L : ℕ) :
    (z - 1) * (∑ ℓ ∈ Finset.range L, z ^ ℓ) = z ^ L - 1 := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- **Theorem 2 (Zero-grid coherent null collapse — Theorem 1a).** At any nonzero
spectral null `z^L = 1` with `z ≠ 1` (i.e. `ω = 2πk/L`, `1 ≤ |k| < L`), the single-pass
zero-CFO coherent sum vanishes identically. -/
theorem coherent_null_cancellation {z : ℂ} {L : ℕ} (hpow : z ^ L = 1) (hne : z ≠ 1) :
    ∑ ℓ ∈ Finset.range L, z ^ ℓ = 0 := by
  have hmul : (z - 1) * (∑ ℓ ∈ Finset.range L, z ^ ℓ) = 0 := by
    rw [geom_sum_phasor_identity, hpow, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

/-- **Theorem 3 (Two-tap and even-block antipodal destructive cancellation — Theorem 1a).**
At Nyquist CFO `ω = π` (`z = -1`), any even-length window `2m` (including two-tap `L = 2`)
with arbitrary complex amplitude `a` cancels identically to zero. -/
theorem two_tap_destructive_cancellation (a : ℂ) (m : ℕ) :
    ∑ ℓ ∈ Finset.range (2 * m), a * (-1 : ℂ) ^ ℓ = 0 := by
  rw [← Finset.mul_sum]
  have hpow : (-1 : ℂ) ^ (2 * m) = 1 := by
    rw [pow_mul]
    norm_num
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  rw [coherent_null_cancellation hpow hne, mul_zero]

/-- **Theorem 4 (Exact Dirichlet kernel power attenuation — Theorem 1a & 1b).**
For any window length `L ≥ 1` and angular CFO `ω` with `sin(ω/2) ≠ 0`, the normalized
coherent phasor sum has exact squared magnitude `(sin(ω L / 2) / (L sin(ω / 2)))^2`. -/
theorem dirichlet_kernel_exact_norm_sq (L : ℕ) (hL : 0 < L) (ω : ℝ)
    (hsin : Real.sin (ω / 2) ≠ 0) :
    ‖((L : ℂ)⁻¹) * ∑ ℓ ∈ Finset.range L, Complex.exp (((ℓ : ℝ) * ω : ℂ) * Complex.I)‖ ^ 2 =
      (Real.sin (ω * (L : ℝ) / 2) / ((L : ℝ) * Real.sin (ω / 2))) ^ 2 := by
  set z : ℂ := Complex.exp ((ω : ℂ) * Complex.I) with hz_def
  have hpow_term : ∀ ℓ : ℕ, Complex.exp (((ℓ : ℝ) * ω : ℂ) * Complex.I) = z ^ ℓ := by
    intro ℓ
    rw [hz_def, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsum_eq :
      ∑ ℓ ∈ Finset.range L, Complex.exp (((ℓ : ℝ) * ω : ℂ) * Complex.I) =
        ∑ ℓ ∈ Finset.range L, z ^ ℓ :=
    Finset.sum_congr rfl fun ℓ _ => hpow_term ℓ
  rw [hsum_eq]
  have hgeom := geom_sum_phasor_identity z L
  have hnorm_prod : ‖z - 1‖ ^ 2 * ‖∑ ℓ ∈ Finset.range L, z ^ ℓ‖ ^ 2 = ‖z ^ L - 1‖ ^ 2 := by
    calc ‖z - 1‖ ^ 2 * ‖∑ ℓ ∈ Finset.range L, z ^ ℓ‖ ^ 2
        = (‖z - 1‖ * ‖∑ ℓ ∈ Finset.range L, z ^ ℓ‖) ^ 2 := by ring
      _ = ‖(z - 1) * ∑ ℓ ∈ Finset.range L, z ^ ℓ‖ ^ 2 := by rw [← norm_mul]
      _ = ‖z ^ L - 1‖ ^ 2 := by rw [hgeom]
  have hzL : z ^ L = Complex.exp ((((ω * (L : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    rw [hz_def, ← Complex.exp_nat_mul]
    congr 1
    rw [Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  rw [hz_def, norm_sq_exp_mul_I_sub_one ω] at hnorm_prod
  rw [hzL, norm_sq_exp_mul_I_sub_one (ω * (L : ℝ))] at hnorm_prod
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
  have hnorm_inv : ‖(L : ℂ)⁻¹‖ = (L : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
  rw [norm_mul, hnorm_inv, mul_pow]
  have hsin_sq : Real.sin (ω / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hsin
  have hsum_sq :
      ‖∑ ℓ ∈ Finset.range L, z ^ ℓ‖ ^ 2 =
        Real.sin (ω * (L : ℝ) / 2) ^ 2 / Real.sin (ω / 2) ^ 2 := by
    rw [eq_div_iff hsin_sq]
    linarith
  rw [hsum_sq]
  field_simp [hLne, hsin]

/-- **Theorem 5 (Coherent vs. segmented energy Cauchy-Schwarz bound — Theorem 1b).**
The squared magnitude of the full coherent sum is bounded by `B` times the segmented
noncoherent energy `∑_b ‖m b‖^2`. -/
theorem coherent_le_segmented_energy {ι : Type*} [Fintype ι] (m : ι → ℂ) :
    ‖∑ b : ι, m b‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ b : ι, ‖m b‖ ^ 2 := by
  have htri : ‖∑ b : ι, m b‖ ≤ ∑ b : ι, ‖m b‖ := norm_sum_le Finset.univ m
  have hsq : ‖∑ b : ι, m b‖ ^ 2 ≤ (∑ b : ι, ‖m b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs : (∑ b : ι, ‖m b‖) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ b : ι, ‖m b‖ ^ 2 := by
    have hnn : 0 ≤ ∑ b : ι, ∑ c : ι, (‖m b‖ - ‖m c‖) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp :
        ∑ b : ι, ∑ c : ι, (‖m b‖ - ‖m c‖) ^ 2 =
          2 * ((Fintype.card ι : ℝ) * ∑ b : ι, ‖m b‖ ^ 2 - (∑ b : ι, ‖m b‖) ^ 2) := by
      have hinner : ∀ b : ι,
          ∑ c : ι, (‖m b‖ - ‖m c‖) ^ 2 =
            (Fintype.card ι : ℝ) * ‖m b‖ ^ 2
            - (2 * ∑ c : ι, ‖m c‖) * ‖m b‖
            + ∑ c : ι, ‖m c‖ ^ 2 := by
        intro b
        have h1 : ∀ c : ι, (‖m b‖ - ‖m c‖) ^ 2 =
            ‖m b‖ ^ 2 - (2 * ‖m b‖) * ‖m c‖ + ‖m c‖ ^ 2 := fun c => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    linarith
  exact hsq.trans hcs

/-- **Theorem 6 (Inter-segment phase invariance of noncentrality — Theorem 1b).**
Unit-modulus inter-segment CFO phase rotations `u b` (`‖u b‖ = 1`) cancel identically
in the segmented noncoherent statistic, preserving total noncentrality `γ (B L_seg) d^2`. -/
theorem segmented_noncentrality_exact (B : ℕ) (γ L_seg d : ℝ) (c : ℂ) (u : Fin B → ℂ)
    (hu : ∀ b, ‖u b‖ = 1) (hc : ‖c‖ ^ 2 = γ * L_seg * d ^ 2) :
    ∑ b : Fin B, ‖c * u b‖ ^ 2 = γ * ((B : ℝ) * L_seg) * d ^ 2 := by
  have hterm : ∀ b : Fin B, ‖c * u b‖ ^ 2 = γ * L_seg * d ^ 2 := by
    intro b
    rw [norm_mul, hu b, mul_one, hc]
  simp only [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

/-- **Theorem 7 (Strict positivity & Hellinger/rational lower bounds of χ² Chernoff rate — Theorem 1b).**
For every normalized threshold `t > 1`, the exact Gamma/χ² Cramér rate satisfies
`(t - 1)^2 / (4 t) ≤ (√t - 1)^2 ≤ t - 1 - ln t` and hence `t - 1 - ln t > 0`. -/
theorem chi2_chernoff_exponent_pos {t : ℝ} (ht : 1 < t) :
    (t - 1) ^ 2 / (4 * t) ≤ t - 1 - Real.log t ∧
    (Real.sqrt t - 1) ^ 2 ≤ t - 1 - Real.log t ∧
    0 < t - 1 - Real.log t := by
  have htpos : 0 < t := by linarith
  have hspos : 0 < Real.sqrt t := Real.sqrt_pos.mpr htpos
  have hs_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt (le_of_lt htpos)
  have hlog_sqrt : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 :=
    Real.log_le_sub_one_of_pos hspos
  have hlog_t : Real.log t = 2 * Real.log (Real.sqrt t) := by
    conv_lhs => rw [← hs_sq]
    rw [Real.log_pow]
    norm_num
  have hhell : (Real.sqrt t - 1) ^ 2 ≤ t - 1 - Real.log t := by
    have : (Real.sqrt t - 1) ^ 2 = t - 1 - 2 * (Real.sqrt t - 1) := by nlinarith
    linarith
  have hs_gt1 : 1 < Real.sqrt t := by
    have h1 : Real.sqrt 1 < Real.sqrt t := Real.sqrt_lt_sqrt (by norm_num) ht
    simpa using h1
  have hrat : (t - 1) ^ 2 / (4 * t) ≤ (Real.sqrt t - 1) ^ 2 := by
    rw [div_le_iff₀ (by positivity : 0 < 4 * t)]
    have hfac : t - 1 = (Real.sqrt t - 1) * (Real.sqrt t + 1) := by nlinarith
    have hsum_le : Real.sqrt t + 1 ≤ 2 * Real.sqrt t := by linarith
    have hsum_sq : (Real.sqrt t + 1) ^ 2 ≤ (2 * Real.sqrt t) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum_le 2
    have hsq_eq : (2 * Real.sqrt t) ^ 2 = 4 * t := by nlinarith
    have hsq_nn : 0 ≤ (Real.sqrt t - 1) ^ 2 := sq_nonneg _
    calc (t - 1) ^ 2
        = (Real.sqrt t - 1) ^ 2 * (Real.sqrt t + 1) ^ 2 := by rw [hfac]; ring
      _ ≤ (Real.sqrt t - 1) ^ 2 * (4 * t) := by
          exact mul_le_mul_of_nonneg_left (hsum_sq.trans_eq hsq_eq) hsq_nn
  have hpos : 0 < (Real.sqrt t - 1) ^ 2 := by
    have : 0 < Real.sqrt t - 1 := by linarith
    positivity
  exact ⟨hrat.trans hhell, hhell, lt_of_lt_of_le hpos hhell⟩

/-- **Theorem 8 (Laurent-Massart rate dominance — Theorem 1b).** For every `v ≥ 0`,
setting `τ = 1 + √(2v) + v` guarantees `τ - 1 - ln τ ≥ v`, certifying the explicit
stream-wide FA threshold `η_LM = B + √(2 B ln(N_pos/α)) + ln(N_pos/α)`. -/
theorem laurent_massart_rate_dominance {v : ℝ} (hv : 0 ≤ v) :
    let τ := 1 + Real.sqrt (2 * v) + v
    v ≤ τ - 1 - Real.log τ := by
  intro τ
  set u := Real.sqrt (2 * v) with hu_def
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 / 2 = v := by
    rw [hu_def, Real.sq_sqrt (by linarith)]
    ring
  have hτ_eq : τ = 1 + u + u ^ 2 / 2 := by
    dsimp only [τ]
    rw [← hu_def, hu2]
  have hτ_pos : 0 < τ := by
    rw [hτ_eq]
    positivity
  have hexp : τ ≤ Real.exp u := by
    rw [hτ_eq]
    exact quadratic_le_exp_nonneg hu
  have hlog : Real.log τ ≤ u := by
    have h1 := Real.log_le_log hτ_pos hexp
    rwa [Real.log_exp] at h1
  dsimp only [τ]
  linarith

/-- **Theorem 9 (Closed-form Hellinger-Chernoff lower-tail MD exponent — Theorem 1b).**
Evaluating the noncentral `χ²_{2B}(2λ)` Laplace exponent `B ln(1+s) + sλ/(1+s) - sη`
at `s = √((B + λ)/η) - 1 > 0` yields the strictly positive closed-form lower bound
`(√(B + λ) - √η)^2 > 0` (and its rational corollary `(B + λ - η)^2 / (4(B + λ))`). -/
theorem md_hellinger_chernoff_exponent {B lam η : ℝ}
    (hB : 0 < B) (hlam : 0 ≤ lam) (hη : 0 < η) (hgap : η < B + lam) :
    let s := Real.sqrt ((B + lam) / η) - 1
    (B + lam - η) ^ 2 / (4 * (B + lam)) ≤ (Real.sqrt (B + lam) - Real.sqrt η) ^ 2 ∧
    (Real.sqrt (B + lam) - Real.sqrt η) ^ 2 ≤
      B * Real.log (1 + s) + s * lam / (1 + s) - s * η ∧
    0 < (Real.sqrt (B + lam) - Real.sqrt η) ^ 2 := by
  intro s
  have hBL : 0 < B + lam := by linarith
  have hratio_gt1 : 1 < (B + lam) / η := (one_lt_div hη).mpr hgap
  have h1s_eq : 1 + s = Real.sqrt ((B + lam) / η) := by dsimp only [s]; ring
  have h1s_pos : 0 < 1 + s := by
    rw [h1s_eq]
    exact Real.sqrt_pos.mpr (div_pos hBL hη)
  have hlog_lb : s / (1 + s) ≤ Real.log (1 + s) := by
    have h1 := Real.one_sub_inv_le_log_of_pos h1s_pos
    have h2 : 1 - (1 + s)⁻¹ = s / (1 + s) := by
      field_simp [ne_of_gt h1s_pos]
      ring
    linarith
  have hPhi_lb :
      s * (B + lam) / (1 + s) - s * η ≤
        B * Real.log (1 + s) + s * lam / (1 + s) - s * η := by
    have hBmul : B * (s / (1 + s)) ≤ B * Real.log (1 + s) :=
      mul_le_mul_of_nonneg_left hlog_lb (le_of_lt hB)
    have hlin : B * (s / (1 + s)) + s * lam / (1 + s) = s * (B + lam) / (1 + s) := by ring
    linarith
  have hsq_split : Real.sqrt ((B + lam) / η) = Real.sqrt (B + lam) / Real.sqrt η :=
    Real.sqrt_div (le_of_lt hBL) η
  have hsqrt_BL_pos : 0 < Real.sqrt (B + lam) := Real.sqrt_pos.mpr hBL
  have hsqrt_η_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  have hsqrt_BL_sq : Real.sqrt (B + lam) ^ 2 = B + lam := Real.sq_sqrt (le_of_lt hBL)
  have hsqrt_η_sq : Real.sqrt η ^ 2 = η := Real.sq_sqrt (le_of_lt hη)
  have halg : s * (B + lam) / (1 + s) - s * η = (Real.sqrt (B + lam) - Real.sqrt η) ^ 2 := by
    rw [h1s_eq]
    dsimp only [s]
    rw [hsq_split]
    have hne1 : Real.sqrt (B + lam) ≠ 0 := ne_of_gt hsqrt_BL_pos
    have hne2 : Real.sqrt η ≠ 0 := ne_of_gt hsqrt_η_pos
    field_simp [hne1, hne2]
    nlinarith [hsqrt_BL_sq, hsqrt_η_sq]
  have hsqrt_lt : Real.sqrt η < Real.sqrt (B + lam) :=
    Real.sqrt_lt_sqrt (le_of_lt hη) hgap
  have hrat : (B + lam - η) ^ 2 / (4 * (B + lam)) ≤ (Real.sqrt (B + lam) - Real.sqrt η) ^ 2 := by
    rw [div_le_iff₀ (by positivity : 0 < 4 * (B + lam))]
    have hfac : B + lam - η =
        (Real.sqrt (B + lam) - Real.sqrt η) * (Real.sqrt (B + lam) + Real.sqrt η) := by
      nlinarith [hsqrt_BL_sq, hsqrt_η_sq]
    have hsum_le : Real.sqrt (B + lam) + Real.sqrt η ≤ 2 * Real.sqrt (B + lam) := by linarith
    have hsum_sq : (Real.sqrt (B + lam) + Real.sqrt η) ^ 2 ≤ (2 * Real.sqrt (B + lam)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum_le 2
    have h4 : (2 * Real.sqrt (B + lam)) ^ 2 = 4 * (B + lam) := by nlinarith [hsqrt_BL_sq]
    have hnn : 0 ≤ (Real.sqrt (B + lam) - Real.sqrt η) ^ 2 := sq_nonneg _
    calc (B + lam - η) ^ 2
        = (Real.sqrt (B + lam) - Real.sqrt η) ^ 2 * (Real.sqrt (B + lam) + Real.sqrt η) ^ 2 := by
            rw [hfac]; ring
      _ ≤ (Real.sqrt (B + lam) - Real.sqrt η) ^ 2 * (4 * (B + lam)) :=
            mul_le_mul_of_nonneg_left (hsum_sq.trans_eq h4) hnn
  have hpos : 0 < (Real.sqrt (B + lam) - Real.sqrt η) ^ 2 := by
    have : 0 < Real.sqrt (B + lam) - Real.sqrt η := by linarith
    positivity
  exact ⟨hrat, by linarith, hpos⟩

/-- **Theorem 10 (Minimax χ² second-moment energy lower bounds — Theorem 2a).**
From the Le Cam TV-χ² relation `1 - ε ≤ (1/2)√χ²` and `χ² ≤ (M - 1) / K`:
(a) Coherent regime (`M ≤ exp(2 E)`) enforces `E ≥ (1/2) ln(1 + 4(1 - ε)^2 K)`;
(b) `B`-segment incoherent regime (`M ≤ exp(E^2 / B)` and `M ≤ exp(2 E)`) enforces both
`E ≥ √(B ln(1 + 4(1 - ε)^2 K))` and `E ≥ (1/2) ln(1 + 4(1 - ε)^2 K)`. -/
theorem minimax_second_moment_lower_bounds {ε K B E chi2 M : ℝ}
    (hε1 : ε < 1) (hK : 0 < K) (hB : 0 < B) (hE : 0 ≤ E) (hchi : 0 ≤ chi2)
    (hlecam : 1 - ε ≤ Real.sqrt chi2 / 2)
    (hchi_ub : chi2 ≤ (M - 1) / K)
    (hM_coh : M ≤ Real.exp (2 * E))
    (hM_seg : M ≤ Real.exp (E ^ 2 / B)) :
    (1 / 2) * Real.log (1 + 4 * (1 - ε) ^ 2 * K) ≤ E ∧
    Real.sqrt (B * Real.log (1 + 4 * (1 - ε) ^ 2 * K)) ≤ E := by
  have h1ε : 0 < 1 - ε := by linarith
  have hsq : (2 * (1 - ε)) ^ 2 ≤ (Real.sqrt chi2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [Real.sq_sqrt hchi] at hsq
  have hchi_lb : 4 * (1 - ε) ^ 2 ≤ chi2 := by linarith
  have hM_lb : 1 + 4 * (1 - ε) ^ 2 * K ≤ M := by
    have : 4 * (1 - ε) ^ 2 * K ≤ M - 1 := by
      have h1 := (le_div_iff₀ hK).mp (hchi_lb.trans hchi_ub)
      linarith
    linarith
  have hpos : 0 < 1 + 4 * (1 - ε) ^ 2 * K := by positivity
  have hlog_coh : Real.log (1 + 4 * (1 - ε) ^ 2 * K) ≤ 2 * E := by
    have h1 := Real.log_le_log hpos (hM_lb.trans hM_coh)
    rwa [Real.log_exp] at h1
  have hlog_seg : Real.log (1 + 4 * (1 - ε) ^ 2 * K) ≤ E ^ 2 / B := by
    have h1 := Real.log_le_log hpos (hM_lb.trans hM_seg)
    rwa [Real.log_exp] at h1
  have hE_sq : B * Real.log (1 + 4 * (1 - ε) ^ 2 * K) ≤ E ^ 2 := by
    have h1 := (le_div_iff₀ hB).mp hlog_seg
    linarith
  have hsqrt : Real.sqrt (B * Real.log (1 + 4 * (1 - ε) ^ 2 * K)) ≤ E := by
    calc Real.sqrt (B * Real.log (1 + 4 * (1 - ε) ^ 2 * K))
        ≤ Real.sqrt (E ^ 2) := Real.sqrt_le_sqrt hE_sq
      _ = E := Real.sqrt_sq hE
  exact ⟨by linarith, hsqrt⟩

/-- **Theorem 11 (Two-stage MD decomposition and FA monotonicity — Theorem 2b).**
On any finite probability space `(Ω, p)`:
(1) `P(¬(E₁ ∧ E₂)) = P(¬E₁) + P(E₁ ∧ ¬E₂)` (exact disjoint decomposition);
(2) `P(¬(E₁ ∧ E₂)) ≤ P(¬E₁) + P(E₁ ∧ ¬E₂) / P(E₁)` whenever `P(E₁) > 0`;
(3) For stream-wide FA events `A(τ), B(τ)`, `P(∃ τ, A τ ∧ B τ) ≤ P(∃ τ, B τ)`. -/
theorem two_stage_error_decomposition {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (p : Ω → ℝ) (hp_nn : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1)
    (E₁ E₂ : Ω → Prop) [DecidablePred E₁] [DecidablePred E₂]
    (hE₁_pos : 0 < ∑ ω : Ω, if E₁ ω then p ω else 0)
    (A B : ι → Ω → Prop) [∀ τ, DecidablePred (A τ)] [∀ τ, DecidablePred (B τ)] :
    (∑ ω : Ω, if ¬(E₁ ω ∧ E₂ ω) then p ω else 0) =
      (∑ ω : Ω, if ¬E₁ ω then p ω else 0) +
      (∑ ω : Ω, if E₁ ω ∧ ¬E₂ ω then p ω else 0) ∧
    (∑ ω : Ω, if ¬(E₁ ω ∧ E₂ ω) then p ω else 0) ≤
      (∑ ω : Ω, if ¬E₁ ω then p ω else 0) +
      (∑ ω : Ω, if E₁ ω ∧ ¬E₂ ω then p ω else 0) /
        (∑ ω : Ω, if E₁ ω then p ω else 0) ∧
    (∑ ω : Ω, if ∃ τ : ι, A τ ω ∧ B τ ω then p ω else 0) ≤
      (∑ ω : Ω, if ∃ τ : ι, B τ ω then p ω else 0) := by
  have hdecomp :
      (∑ ω : Ω, if ¬(E₁ ω ∧ E₂ ω) then p ω else 0) =
        (∑ ω : Ω, if ¬E₁ ω then p ω else 0) +
        (∑ ω : Ω, if E₁ ω ∧ ¬E₂ ω then p ω else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases h1 : E₁ ω <;> by_cases h2 : E₂ ω <;> simp [h1, h2]
  have hE₁_le1 : (∑ ω : Ω, if E₁ ω then p ω else 0) ≤ 1 := by
    rw [← hp_sum]
    apply Finset.sum_le_sum
    intro ω _
    by_cases h1 : E₁ ω <;> simp [h1, hp_nn ω]
  have hnum_nn : 0 ≤ ∑ ω : Ω, if E₁ ω ∧ ¬E₂ ω then p ω else 0 := by
    apply Finset.sum_nonneg
    intro ω _
    by_cases h : E₁ ω ∧ ¬E₂ ω <;> simp [h, hp_nn ω]
  have hcond :
      (∑ ω : Ω, if E₁ ω ∧ ¬E₂ ω then p ω else 0) ≤
        (∑ ω : Ω, if E₁ ω ∧ ¬E₂ ω then p ω else 0) /
          (∑ ω : Ω, if E₁ ω then p ω else 0) := by
    rw [le_div_iff₀ hE₁_pos]
    nlinarith
  have hfa :
      (∑ ω : Ω, if ∃ τ : ι, A τ ω ∧ B τ ω then p ω else 0) ≤
        (∑ ω : Ω, if ∃ τ : ι, B τ ω then p ω else 0) := by
    apply Finset.sum_le_sum
    intro ω _
    by_cases hAB : ∃ τ : ι, A τ ω ∧ B τ ω
    · have hEx : ∃ τ : ι, B τ ω := by
        rcases hAB with ⟨τ, _, hB⟩
        exact ⟨τ, hB⟩
      simp [hAB, hEx]
    · by_cases hEx : ∃ τ : ι, B τ ω <;> simp [hAB, hEx, hp_nn ω]
  exact ⟨hdecomp, by linarith, hfa⟩

/-- **Theorem 12 (Expected two-stage raw-IQ MAC identity — Theorem 2b).**
Summing slot survival probabilities (`p_hit` at true slot `τ₀` and `α₁` at the
`N_pos - 1` noise slots) yields the exact expected MAC identity and its `p_hit ≤ 1` bound. -/
theorem two_stage_expected_macs_identity (N_pos : ℕ)
    (τ₀ : Fin N_pos) (mac_coarse mac_fine p_hit α₁ : ℝ)
    (hfine : 0 ≤ mac_fine) (hhit : p_hit ≤ 1) :
    mac_coarse +
        (∑ τ : Fin N_pos, if τ = τ₀ then p_hit else α₁) * mac_fine =
      mac_coarse + (p_hit + ((N_pos : ℝ) - 1) * α₁) * mac_fine ∧
    mac_coarse + (p_hit + ((N_pos : ℝ) - 1) * α₁) * mac_fine ≤
      mac_coarse + (1 + ((N_pos : ℝ) - 1) * α₁) * mac_fine := by
  have hsum : (∑ τ : Fin N_pos, if τ = τ₀ then p_hit else α₁) =
      p_hit + ((N_pos : ℝ) - 1) * α₁ := by
    have hrew : ∀ τ : Fin N_pos,
        (if τ = τ₀ then p_hit else α₁) = α₁ + (if τ = τ₀ then p_hit - α₁ else 0) := by
      intro τ
      by_cases h : τ = τ₀ <;> simp [h]
    simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ]
    simp only [ite_true]
    ring
  refine ⟨by rw [hsum], ?_⟩
  nlinarith

/-- **Theorem 13 (Exact two-stage strict speedup criterion — Theorem 2b).**
The end-to-end raw-IQ arithmetic speedup strictly exceeds `R > 0` if and only if
Stage-I false-pass rate `α₁` satisfies `α₁ < α_*(R)`. -/
theorem two_stage_strict_speedup_iff {N_pos : ℕ} (hN : 2 ≤ N_pos)
    {C_base c₁ C₂ R α₁ : ℝ}
    (hc₁ : 0 < c₁) (hC₂ : 0 < C₂) (hR : 0 < R) (hα₁ : 0 ≤ α₁) :
    ((N_pos : ℝ) * C_base) /
        ((N_pos : ℝ) * c₁ + (1 + ((N_pos : ℝ) - 1) * α₁) * C₂) > R ↔
      α₁ < ((N_pos : ℝ) * (C_base - R * c₁) - R * C₂) /
        (R * ((N_pos : ℝ) - 1) * C₂) := by
  have hN1 : (0 : ℝ) < (N_pos : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N_pos : ℝ) := by exact_mod_cast hN
    linarith
  have hNpos : (0 : ℝ) < (N_pos : ℝ) := by linarith
  have hden : 0 < (N_pos : ℝ) * c₁ + (1 + ((N_pos : ℝ) - 1) * α₁) * C₂ := by positivity
  have hden_rhs : 0 < R * ((N_pos : ℝ) - 1) * C₂ := by positivity
  rw [gt_iff_lt, lt_div_iff₀ hden, lt_div_iff₀ hden_rhs]
  constructor <;> intro h <;> linarith

/-- **Theorem 14 (Full coherent CRLB dominates B-segment estimation by > B² — Theorem 2b).**
With `L = B * L_seg` (`B ≥ 2, L_seg ≥ 2`), the centered time-index variance yields
exact Fisher information `I_coh = γ L (L^2 - 1) / 6`, proving that Stage-II full coherent
refinement achieves strictly more than a `B²`-fold CFO variance reduction over
phase-decoupled `B`-segment estimation. -/
theorem coherent_crlb_dominates_segmented (B L_seg : ℕ) (hB : 2 ≤ B) (hLseg : 2 ≤ L_seg)
    (γ : ℝ) (hγ : 0 < γ) :
    let L := B * L_seg
    (2 * γ * ∑ ℓ ∈ Finset.range L, ((ℓ : ℝ) - ((L : ℝ) - 1) / 2) ^ 2 =
      γ * (L : ℝ) * ((L : ℝ) ^ 2 - 1) / 6) ∧
    (6 / (γ * (L : ℝ) * ((L : ℝ) ^ 2 - 1))) * (B : ℝ) ^ 2 <
      6 / (γ * (L : ℝ) * ((L_seg : ℝ) ^ 2 - 1)) := by
  intro L
  have hI : 2 * γ * ∑ ℓ ∈ Finset.range L, ((ℓ : ℝ) - ((L : ℝ) - 1) / 2) ^ 2 =
      γ * (L : ℝ) * ((L : ℝ) ^ 2 - 1) / 6 := by
    have hsum := centered_time_sum_squares L
    have hmul := congrArg (fun x => γ * x / 6) hsum
    linarith
  have hBr : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hLr : (2 : ℝ) ≤ (L_seg : ℝ) := by exact_mod_cast hLseg
  have hL_eq : (L : ℝ) = (B : ℝ) * (L_seg : ℝ) := by
    dsimp only [L]; push_cast; ring
  have hL_ge4 : (4 : ℝ) ≤ (L : ℝ) := by rw [hL_eq]; nlinarith
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hseg_pos : (0 : ℝ) < (L_seg : ℝ) ^ 2 - 1 := by nlinarith
  have hfull_pos : (0 : ℝ) < (L : ℝ) ^ 2 - 1 := by nlinarith
  have hd1 : 0 < γ * (L : ℝ) * ((L : ℝ) ^ 2 - 1) := by positivity
  have hd2 : 0 < γ * (L : ℝ) * ((L_seg : ℝ) ^ 2 - 1) := by positivity
  refine ⟨hI, ?_⟩
  rw [div_mul_eq_mul_div, div_lt_div_iff₀ hd1 hd2]
  have hB2_gt1 : (1 : ℝ) < (B : ℝ) ^ 2 := by nlinarith
  have hγL : 0 < γ * (L : ℝ) := by positivity
  have hgap : (B : ℝ) ^ 2 * ((L_seg : ℝ) ^ 2 - 1) < (L : ℝ) ^ 2 - 1 := by
    rw [hL_eq]
    nlinarith
  have hscaled : 6 * (γ * (L : ℝ)) * ((B : ℝ) ^ 2 * ((L_seg : ℝ) ^ 2 - 1)) <
      6 * (γ * (L : ℝ)) * ((L : ℝ) ^ 2 - 1) :=
    mul_lt_mul_of_pos_left hgap (by positivity)
  linarith

#print axioms geom_sum_phasor_identity
#print axioms coherent_null_cancellation
#print axioms two_tap_destructive_cancellation
#print axioms dirichlet_kernel_exact_norm_sq
#print axioms coherent_le_segmented_energy
#print axioms segmented_noncentrality_exact
#print axioms chi2_chernoff_exponent_pos
#print axioms laurent_massart_rate_dominance
#print axioms md_hellinger_chernoff_exponent
#print axioms minimax_second_moment_lower_bounds
#print axioms two_stage_error_decomposition
#print axioms two_stage_expected_macs_identity
#print axioms two_stage_strict_speedup_iff
#print axioms coherent_crlb_dominates_segmented

end UncutDiscovery
