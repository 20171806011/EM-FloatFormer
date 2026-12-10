import Archive
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

namespace Q1LateModal
open Finset Real

variable {T : Type*}

/-- Finite log-sum inequality with nonnegative alternative mass, including
zero-support alternatives, and positive null mass on the declared carrier. -/
theorem finite_log_sum (H : Finset T) (p q : T → ℝ) (hp : ∀ t ∈ H, 0 ≤ p t)
    (hq : ∀ t ∈ H, 0 < q t) (hqtotal : 0 < ∑ t ∈ H, q t) :
    (∑ t ∈ H, p t) * log ((∑ t ∈ H, p t)/(∑ t ∈ H, q t)) ≤
      ∑ t ∈ H, p t * log (p t/q t) := by
  let Q := ∑ t ∈ H, q t
  let P := ∑ t ∈ H, p t
  have Hsum : ∑ t ∈ H, q t / Q = 1 := by
    rw [← sum_div,div_self hqtotal.ne']
  have j := convexOn_mul_log.map_sum_le
    (t := H) (w := fun t => q t / Q) (p := fun t => p t/q t)
    (fun t ht => div_nonneg (hq t ht).le hqtotal.le) Hsum
    (fun t ht => show p t/q t ∈ Set.Ici 0 from div_nonneg (hp t ht) (hq t ht).le)
  simp only [smul_eq_mul] at j
  have y (t : T) (ht : t ∈ H) : q t/Q*(p t/q t) = p t/Q := by
    field_simp [(hq t ht).ne',hqtotal.ne']
  have yy : (∑ t ∈ H, q t/Q*(p t/q t)) = P/Q :=
    (sum_congr rfl y).trans (sum_div ..).symm
  have zz : (∑ t ∈ H, q t/Q*(p t/q t*log (p t/q t))) =
      (∑ t ∈ H, p t*log (p t/q t))/Q := by
    rw [sum_div]
    apply sum_congr rfl
    intro t ht
    rw [← mul_assoc,y t ht,div_mul_eq_mul_div]
  rw [yy,zz,div_mul_eq_mul_div] at j
  exact (div_le_div_iff_of_pos_right hqtotal).mp j

noncomputable def binaryD (p q : ℝ) : ℝ :=
    p*log (p/q) + (1-p)*log ((1-p)/(1-q))

theorem binary_event_reduction [Fintype T] [DecidableEq T] (H : Finset T) (p q : T → ℝ)
    (hp : ∀ t, 0 ≤ p t) (hq : ∀ t, 0 < q t) (hp1 : ∑ t, p t = 1)
    (hq1 : ∑ t, q t = 1)
    (h1 : H.Nonempty) (h2 : ((univ : Finset T) \ H).Nonempty) :
    binaryD (∑ t ∈ H, p t) (∑ t ∈ H, q t) ≤
      ∑ t, p t*log (p t/q t) := by
  let K : Finset T := univ \ H
  have a : 0 < ∑ t ∈ H, q t := sum_pos (fun t _ => hq t) h1
  have b : 0 < ∑ t ∈ K, q t := sum_pos (fun t _ => hq t) h2
  have P : (∑ t ∈ K, p t) = 1-(∑ t ∈ H, p t) := by
    unfold K
    have e := sum_sdiff (f := p) (subset_univ H)
    linarith
  have Q : (∑ t ∈ K, q t) = 1-(∑ t ∈ H, q t) := by
    unfold K
    have e := sum_sdiff (f := q) (subset_univ H)
    linarith
  have w := add_le_add (finite_log_sum H p q (fun t _ => hp t) (fun t _ => hq t) a)
    (finite_log_sum K p q (fun t _ => hp t) (fun t _ => hq t) b)
  rw [P,Q] at w
  unfold K at w
  rw [add_comm (∑ x ∈ H, p x * log (p x / q x)),sum_sdiff (subset_univ H)] at w
  exact w

theorem binary_zero_miss_identity (q : ℝ) :
    binaryD 1 q = -log q := by
  simp [binaryD]

theorem dyadic_threshold_rearrange (M k b s : ℕ) (hM : 0 < M)
    (h : (((2 : ℝ)^b * ((2 : ℝ)^s)^M)⁻¹) ^ ((M : ℝ)⁻¹) ≤ ((2 : ℝ)^k)⁻¹) :
    k*M ≤ b+s*M := by
  have hMR : (0:ℝ)<M := by exact_mod_cast hM
  have f := Real.rpow_le_rpow (by positivity) h hMR.le
  rw [← Real.rpow_mul (by positivity),inv_mul_cancel₀ hMR.ne',Real.rpow_one,Real.rpow_natCast] at f
  rw [inv_pow,← pow_mul,← pow_add,← pow_mul] at f
  have g := (inv_le_inv₀ (by positivity : 0 < (2:ℝ)^(b+s*M))
    (by positivity : 0 < (2:ℝ)^(k*M))).mp f
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp g

#print axioms finite_log_sum
#print axioms binary_event_reduction
#print axioms binary_zero_miss_identity
#print axioms dyadic_threshold_rearrange
end Q1LateModal
