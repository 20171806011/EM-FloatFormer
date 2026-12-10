import CantorFamily
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The three coordinates s,v,z are fixed throughout the conditional
risk calculation. The scalar integrated below is the independent noise
in the single measurement. The generic result covers any probability
law of finite unit second moment. -/
open MeasureTheory ProbabilityTheory

namespace M2Dec08.GaussianTube

noncomputable def action (t₀ t : ℝ) := (3 / 2 : ℝ) * |t-t₀|

theorem action_range {t₀ t : ℝ} (h₀ : 1/3 ≤ t₀) (h₁ : t₀ ≤ 2/3)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : 0 ≤ action t₀ t ∧ action t₀ t ≤ 1 := by
  unfold action
  have h : |t-t₀| ≤ 2/3 := abs_le.mpr ⟨by linarith, by linarith⟩
  constructor
  · positivity
  · linarith

noncomputable def sensor (s v σ t₀ t g : ℝ) := v - action t₀ t*s + σ*g

/-- Decoder using a single observed sensor value y. The branch at the
reference query agrees with the limit in risk and uses no observation. -/
noncomputable def decode (F : ℝ → ℝ) (lo hi v₀ z₀ t₀ t y : ℝ) : ℝ :=
  if t = t₀ then z₀-t₀*F lo else
    z₀-t*F lo+(t₀-t)*(F (max lo (min hi ((v₀-y)/action t₀ t))) - F lo)

theorem reference_query (F : ℝ → ℝ) (lo hi v₀ z₀ t₀ y : ℝ) :
    decode F lo hi v₀ z₀ t₀ t₀ y = z₀-t₀*F lo := by simp [decode]

/-- The elementary pathwise comparison plugs the actual folded sensor
and the actual source value z into the decoder. -/
theorem pointwise {F : ℝ → ℝ} {lo hi s v z v₀ z₀ σ t₀ t : ℝ}
    (hs : 0 ≤ σ) (hlo : lo ≤ s) (hhi : s ≤ hi)
    (hv : |v-v₀| ≤ σ/100) (hz : |z-z₀-t₀*(F s-F lo)| ≤ σ/100)
    (lip : ∀ x, lo ≤ x → x ≤ hi → |F x-F s| ≤ 3*|x-s|) (g : ℝ) :
    |decode F lo hi v₀ z₀ t₀ t (sensor s v σ t₀ t g) - (z-t*F s)| ≤
      σ*(2*|g|+3/100) := by
  by_cases eq : t = t₀
  · subst t
    rw [reference_query, show z₀ - t₀ * F lo - (z - t₀ * F s) =
        -(z-z₀-t₀*(F s-F lo)) by ring, abs_neg]
    nlinarith [mul_nonneg hs (abs_nonneg g)]
  · have ht : 0 < |t-t₀| := abs_pos.mpr (sub_ne_zero.mpr eq)
    let y := sensor s v σ t₀ t g
    let x := max lo (min hi ((v₀-y)/action t₀ t))
    have hy : y = v₀-(3/2)*|t-t₀| *s+((v-v₀)+σ*g) := by dsimp [y,sensor,action]; ring
    have bound : |t-t₀| *|F x-F s| ≤ 2*|(v-v₀)+σ*g| := by
      have h := M2CantorFamily.folded_query_error (3/2) |t-t₀| s lo hi v₀
        ((v-v₀)+σ*g) 3 F (by norm_num) ht (by norm_num) hlo hhi lip
      dsimp only [x, action]
      rw [hy]
      convert h using 1; ring
    have herr : decode F lo hi v₀ z₀ t₀ t y -(z-t*F s) =
        (t₀-t)*(F x-F s) + -(z-z₀-t₀*(F s-F lo)) := by
      simp only [decode, ite_eq_right eq, x]
      ring
    change |decode F lo hi v₀ z₀ t₀ t y -(z-t*F s)| ≤ _
    rw [herr]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_sub_comm t₀ t, abs_neg]
    have noise := abs_add_le (v-v₀) (σ*g)
    rw [abs_mul, abs_of_nonneg hs] at noise
    linarith

theorem square_envelope {σ u g : ℝ}
    (h : |u| ≤ σ*(2*|g|+3/100)) :
    u^2 ≤ σ^2 * ((21/5 : ℝ)*g^2+189/10000) := by
  have ha := mul_self_le_mul_self (abs_nonneg u) h
  have hs' : u^2 ≤ σ^2*(2*|g|+3/100)^2 := by
    simpa only [← sq, sq_abs, mul_pow] using ha
  have hb : (2*|g|+3/100)^2 ≤ (21/5 : ℝ)*g^2+189/10000 := by
    have hsq : |g|^2 = g^2 := sq_abs g
    nlinarith only [sq_nonneg (2*|g|-(3:ℝ)/5), hsq]
  exact hs'.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _))

/-- A risk is the integral of the realized squared error. The source
and query are fixed. Only the single noise variable g is integrated. -/
noncomputable def loss (F : ℝ → ℝ) (lo hi s v z v₀ z₀ σ t₀ t g : ℝ) :=
    (decode F lo hi v₀ z₀ t₀ t (sensor s v σ t₀ t g) - (z-t*F s))^2

theorem continuous_loss {F : ℝ → ℝ} (hF : Continuous F) (lo hi s v z v₀ z₀ σ t₀ t : ℝ) :
    Continuous (loss F lo hi s v z v₀ z₀ σ t₀ t) := by
  unfold loss decode sensor
  by_cases ht : t = t₀ <;> simp [ht] <;> fun_prop

/-- The probability-law version needs only a finite unit second moment
of the actual scalar noise; no assumption on the decoder's risk occurs
among the hypotheses. -/
theorem tube_risk_of_second_moment (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (gi : Integrable (fun g : ℝ => g^2) μ) (gm : (∫ g : ℝ, g^2 ∂μ) = 1)
    {F : ℝ → ℝ} (hF : Continuous F) {lo hi s v z v₀ z₀ σ t₀ t : ℝ}
    (hs : 0 < σ) (hlo : lo ≤ s) (hhi : s ≤ hi)
    (hv : |v-v₀| ≤ σ/100) (hz : |z-z₀-t₀*(F s-F lo)| ≤ σ/100)
    (lip : ∀ x, lo ≤ x → x ≤ hi → |F x-F s| ≤ 3*|x-s|) :
    Integrable (loss F lo hi s v z v₀ z₀ σ t₀ t) μ ∧
    (∫ g, loss F lo hi s v z v₀ z₀ σ t₀ t g ∂μ) < (19/3 : ℝ)*σ^2 := by
  let f := loss F lo hi s v z v₀ z₀ σ t₀ t
  let maj := fun g : ℝ => σ^2 * ((21/5 : ℝ)*g^2+189/10000)
  have hiq : Integrable (fun g : ℝ => (21/5 : ℝ)*g^2) μ := gi.const_mul _
  have hic : Integrable (fun _ : ℝ => (189/10000 : ℝ)) μ := integrable_const _
  have him : Integrable maj μ := (hiq.add hic).const_mul _
  have hbd (g : ℝ) : f g ≤ maj g := square_envelope (pointwise hs.le hlo hhi hv hz lip g)
  have hif : Integrable f μ := by
    apply him.mono' (continuous_loss hF lo hi s v z v₀ z₀ σ t₀ t).aestronglyMeasurable
    filter_upwards with g
    have hfpos : 0 ≤ f g := sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hfpos]
    exact hbd g
  refine ⟨hif, ?_⟩
  have hmono := integral_mono hif him hbd
  change (∫ g, f g ∂μ) < _
  have hev : (∫ g, maj g ∂μ) = σ^2*(21/5+189/10000) := by
    dsimp [maj]
    rw [integral_const_mul, integral_add hiq hic, integral_const_mul, gm, integral_const]
    simp
  rw [hev] at hmono
  nlinarith [sq_pos_of_pos hs]

/-- Specialization to Mathlib's standard Gaussian law. -/
theorem gaussian_tube_risk {F : ℝ → ℝ} (hF : Continuous F)
    {lo hi s v z v₀ z₀ σ t₀ t : ℝ}
    (hs : 0 < σ) (hlo : lo ≤ s) (hhi : s ≤ hi)
    (hv : |v-v₀| ≤ σ/100) (hz : |z-z₀-t₀*(F s-F lo)| ≤ σ/100)
    (lip : ∀ x, lo ≤ x → x ≤ hi → |F x-F s| ≤ 3*|x-s|) :
    Integrable (loss F lo hi s v z v₀ z₀ σ t₀ t) (gaussianReal 0 1) ∧
    (∫ g, loss F lo hi s v z v₀ z₀ σ t₀ t g ∂gaussianReal 0 1) < (19/3 : ℝ)*σ^2 := by
  have gi : MemLp (fun g : ℝ => g) 2 (gaussianReal 0 1) :=
    memLp_two_of_variance_ne_zero (by fun_prop) (by simp)
  have gm : (∫ g : ℝ, g^2 ∂gaussianReal 0 1) = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa using h
  exact tube_risk_of_second_moment _ gi.integrable_sq gm hF hs hlo hhi hv hz lip

noncomputable def curve (s : ℝ) := s+Real.exp s

/-- Verified on the whole physical S support, including both endpoints. -/
theorem curve_lipschitz {x y : ℝ} (hx : x ≤ Real.log 2) (hy : y ≤ Real.log 2) :
    |curve x-curve y| ≤ 3*|x-y| := by
  have ordered {a b : ℝ} (hab : a ≤ b) (hb : b ≤ Real.log 2) :
      0 ≤ curve b-curve a ∧ curve b-curve a ≤ 3*(b-a) := by
    have heb : Real.exp b ≤ 2 := (Real.exp_le_exp.mpr hb).trans_eq (Real.exp_log (by norm_num))
    have he : Real.exp b * Real.exp (a-b) = Real.exp a := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hlow := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-b)) (Real.exp_pos b).le
    have hdiff := mul_le_mul_of_nonneg_right heb (sub_nonneg.mpr hab)
    rw [he] at hlow
    unfold curve
    constructor
    · linarith [Real.exp_le_exp.mpr hab]
    · nlinarith
  rcases le_total y x with o | o
  · obtain ⟨hl,hh⟩ := ordered o hx
    rwa [abs_of_nonneg hl, abs_of_nonneg (sub_nonneg.mpr o)]
  · obtain ⟨hl,hh⟩ := ordered o hy
    rw [abs_sub_comm (curve x), abs_sub_comm x, abs_of_nonneg hl, abs_of_nonneg (sub_nonneg.mpr o)]
    exact hh

/-- Genuine one-read curved experiment on the tube, for every fixed
source including longitudinal endpoints, every query including t=t₀,
and every strictly positive noise scale. -/
theorem curved_gaussian_tube_risk
    {lo hi s v z v₀ z₀ σ t₀ t : ℝ}
    (hs : 0 < σ) (hlo : lo ≤ s) (hhi : s ≤ hi) (hsupp : hi ≤ Real.log 2)
    (hv : |v-v₀| ≤ σ/100) (hz : |z-z₀-t₀*(curve s-curve lo)| ≤ σ/100) :
    Integrable (loss curve lo hi s v z v₀ z₀ σ t₀ t) (gaussianReal 0 1) ∧
    (∫ g, loss curve lo hi s v z v₀ z₀ σ t₀ t g ∂gaussianReal 0 1) < (19/3 : ℝ)*σ^2 :=
  gaussian_tube_risk (by unfold curve; fun_prop) hs hlo hhi hv hz
    (fun _ _ hx => curve_lipschitz (hx.trans hsupp) (hhi.trans hsupp))

#print axioms action_range
#print axioms reference_query
#print axioms pointwise
#print axioms square_envelope
#print axioms continuous_loss
#print axioms tube_risk_of_second_moment
#print axioms gaussian_tube_risk
#print axioms curve_lipschitz
#print axioms curved_gaussian_tube_risk

end M2Dec08.GaussianTube
