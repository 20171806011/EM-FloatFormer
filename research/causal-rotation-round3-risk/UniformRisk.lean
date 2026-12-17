import Receipt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Uniform additive receipt. Integrals below are unnormalized: each is
2σ times the corresponding conditional mean squared error, for σ > 0. -/

noncomputable section
open MeasureTheory Set

namespace UniformRisk

def band (a σ : ℝ) : Set ℝ := Icc (a-σ) (a+σ)

def loss (g : ℝ → ℝ) (x r : ℝ) : ℝ := (g r - x)^2

def area (g : ℝ → ℝ) (a x σ : ℝ) : ℝ :=
  ∫ r in band a σ, loss g x r

variable {a b x y σ ε p : ℝ} {g : ℝ → ℝ}

theorem length (a b σ : ℝ) :
    volume.real (band a σ ∩ band b σ) = max (2*σ - |a-b|) 0 := by
  unfold band
  rw [Icc_inter_Icc, Real.volume_real_Icc]
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (show a-σ ≤ b-σ by linarith),
      min_eq_left (show a+σ ≤ b+σ by linarith)]
    ring_nf
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (show b-σ ≤ a-σ by linarith),
      min_eq_right (show b+σ ≤ a+σ by linarith)]
    ring_nf

theorem square_split (u x y p : ℝ) :
    p * (u-x)^2 + (1-p) * (u-y)^2 =
      p * (1-p) * (x-y)^2 + (u - (p*x + (1-p)*y))^2 := by ring

theorem weighted_lower (ha : IntegrableOn (loss g x) (band a σ))
    (hb : IntegrableOn (loss g y) (band b σ)) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    max (2*σ - |a-b|) 0 * (p * (1-p) * (x-y)^2) ≤
      p * area g a x σ + (1-p) * area g b y σ := by
  let J := band a σ ∩ band b σ
  have hxa : J ⊆ band a σ := inter_subset_left
  have hyb : J ⊆ band b σ := inter_subset_right
  have hx : Integrable (loss g x) (volume.restrict J) := ha.mono_set hxa
  have hy : Integrable (loss g y) (volume.restrict J) := hb.mono_set hyb
  have ux : (∫ r in J, loss g x r) ≤ area g a x σ :=
    setIntegral_mono_set ha (ae_of_all _ (fun _ => sq_nonneg _))
      (ae_of_all _ (fun _ h => hxa h))
  have uy : (∫ r in J, loss g y r) ≤ area g b y σ :=
    setIntegral_mono_set hb (ae_of_all _ (fun _ => sq_nonneg _))
      (ae_of_all _ (fun _ h => hyb h))
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left ux hp)
    (mul_le_mul_of_nonneg_left uy (sub_nonneg.mpr hp')))
  have hJ : volume J ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hxa) measure_Icc_lt_top).ne
  have hconst : IntegrableOn (fun _ => p*(1-p)*(x-y)^2) J :=
    integrableOn_const hJ
  have hbnd : (∫ _ in J, p * (1-p) * (x-y)^2) ≤
      ∫ r in J, p * loss g x r + (1-p) * loss g y r := by
    apply integral_mono hconst ((hx.const_mul p).add (hy.const_mul (1-p)))
    intro r
    change p*(1-p)*(x-y)^2 ≤ p * (g r-x)^2 + (1-p) * (g r-y)^2
    rw [square_split]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [integral_add (hx.const_mul p) (hy.const_mul (1-p)), integral_const_mul p (loss g x),
    integral_const_mul (1-p) (loss g y), setIntegral_const, smul_eq_mul, show volume.real J = _ from length a b σ] at hbnd
  exact hbnd

/-- One decoder achieves the exact pair tradeoff. The arbitrary value off
both bands never matters. -/
theorem pair_attained (a b x y σ m : ℝ) :
    ∃ f : ℝ → ℝ, IntegrableOn (loss f x) (band a σ) ∧
      IntegrableOn (loss f y) (band b σ) ∧
      area f a x σ = max (2*σ - |a-b|) 0 * (m-x)^2 ∧
      area f b y σ = max (2*σ - |a-b|) 0 * (m-y)^2 := by
  classical
  let f := fun r : ℝ => if r ∈ band a σ then (if r ∈ band b σ then m else x) else y
  have ha : MeasurableSet (band a σ) := measurableSet_Icc
  have hb : MeasurableSet (band b σ) := measurableSet_Icc
  have hx : EqOn (loss f x) ((band b σ).indicator (fun _ => (m-x)^2)) (band a σ) := by
    intro r hr
    by_cases h : r ∈ band b σ
    · simp [loss,f,hr,h]
    · simp [loss,f,hr,h]
  have hy : EqOn (loss f y) ((band a σ).indicator (fun _ => (m-y)^2)) (band b σ) := by
    intro r hr
    by_cases h : r ∈ band a σ
    · simp [loss,f,hr,h]
    · simp [loss,f,h]
  have ca : IntegrableOn (fun _ => (m-x)^2) (band a σ) :=
    integrableOn_const (measure_Icc_lt_top.ne)
  have cb : IntegrableOn (fun _ => (m-y)^2) (band b σ) :=
    integrableOn_const (measure_Icc_lt_top.ne)
  refine ⟨f,(ca.indicator hb).congr_fun hx.symm ha,(cb.indicator ha).congr_fun hy.symm hb,?_,?_⟩
  · unfold area
    rw [setIntegral_congr_fun ha hx, setIntegral_indicator hb, setIntegral_const,
      smul_eq_mul, length]
  · unfold area
    rw [setIntegral_congr_fun hb hy, setIntegral_indicator ha, setIntegral_const,
      smul_eq_mul, inter_comm, length]

theorem bayes_attained (a b x y σ p : ℝ) :
    ∃ f : ℝ → ℝ, IntegrableOn (loss f x) (band a σ) ∧
      IntegrableOn (loss f y) (band b σ) ∧
      p * area f a x σ + (1-p) * area f b y σ =
        max (2*σ - |a-b|) 0 * (p*(1-p)*(x-y)^2) := by
  obtain ⟨f,ha,hb,hx,hy⟩ := pair_attained a b x y σ (p*x + (1-p)*y)
  refine ⟨f,ha,hb,?_⟩
  rw [hx,hy]
  ring

theorem minimax_attained (a b x y σ : ℝ) :
    ∃ f : ℝ → ℝ, IntegrableOn (loss f x) (band a σ) ∧
      IntegrableOn (loss f y) (band b σ) ∧
      max (area f a x σ) (area f b y σ) =
        max (2*σ - |a-b|) 0 * ((x-y)^2 / 4) := by
  obtain ⟨f,ha,hb,hx,hy⟩ := pair_attained a b x y σ ((x+y)/2)
  refine ⟨f,ha,hb,?_⟩
  rw [hx,hy,show ((x+y)/2-x)^2 = (x-y)^2/4 by ring,
    show ((x+y)/2-y)^2 = (x-y)^2/4 by ring, max_self]

theorem minimax_lower (ha : IntegrableOn (loss g x) (band a σ))
    (hb : IntegrableOn (loss g y) (band b σ)) :
    max (2*σ - |a-b|) 0 * ((x-y)^2 / 4) ≤ max (area g a x σ) (area g b y σ) := by
  have h := weighted_lower ha hb (p := 1/2) (by norm_num) (by norm_num)
  linarith [le_max_left (area g a x σ) (area g b y σ),le_max_right (area g a x σ) (area g b y σ)]

/-- Pointwise-in-history RMS at the larger uniform radius forces genuine
worst-support service at a smaller radius, without changing the probe. -/
theorem rms_safe {X : Type} {S : Set X} {probe ask : X → ℝ}
    (hs : 0 < σ) (he : 0 ≤ ε)
    (h : ∀ z ∈ S, IntegrableOn (loss g (ask z)) (band (probe z) σ) ∧
      area g (probe z) (ask z) σ ≤ 2*σ*ε^2) :
    Receipt.Safe S probe ask (3*σ/4) (2*ε) := by
  intro z hz w hw hwz
  obtain ⟨ha,ha'⟩ := h z hz
  obtain ⟨hb,hb'⟩ := h w hw
  have hgap : σ/2 ≤ max (2*σ - |probe z - probe w|) 0 :=
    le_trans (by linarith) (le_max_left _ _)
  have hprod := (mul_le_mul_of_nonneg_right hgap
    (show 0 ≤ (ask z - ask w)^2 / 4 from div_nonneg (sq_nonneg _) (by norm_num))).trans
    ((minimax_lower ha hb).trans (max_le ha' hb'))
  have hsq : (ask z - ask w)^2 ≤ (2 * (2*ε))^2 := by
    apply (mul_le_mul_iff_right₀ hs).mp
    linarith
  exact (sq_le_sq₀ (abs_nonneg _) (by linarith : 0 ≤ 2*(2*ε))).mp (by rwa [sq_abs])

end UniformRisk

#print axioms UniformRisk.length
#print axioms UniformRisk.square_split
#print axioms UniformRisk.weighted_lower
#print axioms UniformRisk.pair_attained
#print axioms UniformRisk.bayes_attained
#print axioms UniformRisk.minimax_attained
#print axioms UniformRisk.minimax_lower
#print axioms UniformRisk.rms_safe

