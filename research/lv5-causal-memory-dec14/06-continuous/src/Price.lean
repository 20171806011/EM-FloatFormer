import Construct

noncomputable section
namespace Cst
open Real MeasureTheory

theorem positive_cap {t : ℝ} (ht : 0 < t) (hu : t ≤ π) : 0 < cap t := by
  apply div_pos _ pi_pos
  apply sub_pos.mpr
  rcases lt_trichotomy t (π/2) with hl | he | hg
  · have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hl⟩
    have h := lt_tan ht hl
    rwa [tan_eq_sin_div_cos, lt_div_iff₀ hc] at h
  · rw [he, sin_pi_div_two, cos_pi_div_two, mul_zero]
    exact zero_lt_one
  · have hc := cos_lt_cos_of_nonneg_of_le_pi (by positivity) hu hg
    rw [cos_pi_div_two] at hc
    exact lt_of_lt_of_le (mul_neg_of_pos_of_neg ht hc) (sin_nonneg_of_nonneg_of_le_pi ht.le hu)

theorem h_too_few {m n : ℕ} (C : Code m) (hn : 0 < n) (hm : m < n) :
    hScore C < sectorScore n := by
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht := div_le_self pi_pos.le hnr
  have hp := positive_cap (by positivity) ht
  have ih := hard_bound C _ (by positivity) ht
  have hm' : (m:ℝ) < n := by exact_mod_cast hm
  have h : hScore C < cos (π/n) + (n:ℝ)*cap (π/n) :=
    ih.trans_lt (by linarith [mul_lt_mul_of_pos_right hm' hp])
  refine h.trans_eq ?_
  rw [cap, sectorScore]
  field_simp; ring

theorem price_certificate {m n : ℕ} (C : Code m) (hn : 0 < n) (hm : m < n+n) :
    cap (π/n)/2 ≤ sectorScore n - hScore C + (1-cos (π/n))*(9/14)*(1-eScore C) := by
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht := div_le_self pi_pos.le hnr
  have hp := positive_cap (by positivity) ht
  have h := shared_bound C _ (by positivity) ht
  have hm' : (m:ℝ) + 1 ≤ (n:ℝ)+n := by exact_mod_cast hm
  have ha := mul_le_mul_of_nonneg_right hm' hp.le
  have he : minority C ≤ 9/14*(1-eScore C) := by linarith [easy_bound C]
  have hb := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr (cos_le_one (π/n)))
  have hs : sectorScore n = cos (π/n) + (n:ℝ)*cap (π/n) := by
    rw [cap, sectorScore]
    field_simp; ring
  rw [hs]
  linarith

theorem shared_too_few {m n : ℕ} (C : Code m) (hn : 0 < n) (hm : m < n+n)
    (he : 1 ≤ eScore C) : hScore C < sectorScore n := by
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht := div_le_self pi_pos.le hnr
  have hp := positive_cap (by positivity) ht
  have he' := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (sub_nonneg.mpr (cos_le_one (π/n))) (show (0:ℝ) ≤ 9/14 by norm_num))
    (sub_nonpos.mpr he)
  linarith [price_certificate C hn hm]

theorem delay_doubles (n : ℕ) (hn : 0 < n) :
    ((∃ C : Code n, hScore C = sectorScore n) ∧
      (∀ (m : ℕ) (C : Code m), sectorScore n ≤ hScore C → n ≤ m)) ∧
    ((∃ C : Code (n+n), eScore C = 1 ∧ hScore C = sectorScore n) ∧
      (∀ (m : ℕ) (C : Code m), 1 ≤ eScore C → sectorScore n ≤ hScore C → n+n ≤ m)) := by
  refine ⟨⟨⟨folded n hn, folded_attains n hn⟩, ?_⟩,
    ⟨⟨marked n hn, marked_easy n hn, shared_exact_H n hn⟩, ?_⟩⟩
  · intro m C hh
    exact le_of_not_gt (fun h => (h_too_few C hn h).not_ge hh)
  · intro m C he hh
    exact le_of_not_gt (fun h => (shared_too_few C hn h he).not_ge hh)

theorem sin_cubic (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ π) :
    sin t ≤ t - (2 / π^2 / 3) * t^3 := by
  have hc : Continuous (fun x : ℝ => 1 - 2 / π^2 * x^2) := by fun_prop
  have h := intervalIntegral.integral_mono_on (μ:=volume) ht
    (continuous_cos.intervalIntegrable _ _) (hc.intervalIntegrable _ _) (fun x hx =>
      cos_le_one_sub_mul_cos_sq (by rw [abs_of_nonneg hx.1]; exact hx.2.trans hu))
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y - (2 / π^2 / 3) * y^3)
      (1 - 2 / π^2 * x^2) x := by
    intro x
    convert (hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).const_mul (2 / π^2 / 3)) using 1
    norm_num; ring
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) (hc.intervalIntegrable 0 t)
  rw [no_cos_bias, hh] at h
  simpa using h

theorem defect_lower (n : ℕ) (hn : 0 < n) :
    2/(3*(n:ℝ)^2) ≤ 1-sectorScore n := by
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h := sin_cubic (π/n) (by positivity) (div_le_self pi_pos.le hnr)
  rw [sectorScore]
  have hne : (0:ℝ) < n := by exact_mod_cast hn
  have hh := mul_le_mul_of_nonneg_left h hne.le
  field_simp at hh ⊢
  linarith

theorem defect_rate (n : ℕ) (hn : 0 < n) :
    2/(3*(n:ℝ)^2) ≤ 1-sectorScore n ∧ 1-sectorScore n ≤ π^2/(6*(n:ℝ)^2) :=
  ⟨defect_lower n hn, h_quadratic_defect n hn⟩

end Cst

