import CstPi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
CST-90. Sharp upper bounds directly for real-valued measurable soft angular
cells on the circle. All gains below are post-reduction scores on the two
observable cues; the derivation of the conditional model is documented separately.
-/
noncomputable section
namespace Cst
open MeasureTheory Set Real
open scoped Interval

def mu (f : ℝ → ℝ) := (∫ x in (-π)..π, f x)/(2*π)
abbrev Intg (f : ℝ → ℝ) := IntervalIntegrable f volume (-π) π

theorem mu_const (c : ℝ) : mu (fun _ => c) = c := by
  rw [mu, intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

theorem mu_add {f g : ℝ → ℝ} (hf : Intg f) (hg : Intg g) :
    mu (fun x => f x + g x) = mu f + mu g := by
  rw [mu, intervalIntegral.integral_add hf hg, add_div, mu, mu]

theorem mu_sub {f g : ℝ → ℝ} (hf : Intg f) (hg : Intg g) :
    mu (fun x => f x - g x) = mu f - mu g := by
  rw [mu, intervalIntegral.integral_sub hf hg, sub_div, mu, mu]

theorem mu_cmul (c : ℝ) (f : ℝ → ℝ) : mu (fun x => c*f x) = c*mu f := by
  rw [mu, intervalIntegral.integral_const_mul, mu, mul_div_assoc]

theorem mu_mulc (f : ℝ → ℝ) (c : ℝ) : mu (fun x => f x*c) = mu f*c := by
  rw [mu, intervalIntegral.integral_mul_const, mu]
  ring

theorem mu_mono {f g : ℝ → ℝ} (hf : Intg f) (hg : Intg g)
    (h : ∀ x : ℝ, f x ≤ g x) : mu f ≤ mu g :=
  div_le_div_of_nonneg_right
    (intervalIntegral.integral_mono_on (by linarith [pi_pos]) hf hg (fun x _ => h x)) (by positivity)

theorem no_cos_bias (a b : ℝ) : (∫ x in a..b, cos x) = sin b - sin a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_sin x)
    (continuous_cos.intervalIntegrable a b)

theorem no_sin_bias (a b : ℝ) : (∫ x in a..b, sin x) = cos a - cos b := by
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun x _ => hasDerivAt_cos x) (continuous_sin.neg.intervalIntegrable a b)
  rw [intervalIntegral.integral_neg] at H
  linarith

theorem mu_fourier (x y z : ℝ) :
    mu (fun t => x + y*cos t + z*sin t) = x := by
  rw [mu_add (f:=fun t => x+y*cos t) (g:=fun t => z*sin t)
       ((by fun_prop : Continuous (fun t => x+y*cos t)).intervalIntegrable _ _)
       ((continuous_const.mul continuous_sin).intervalIntegrable _ _),
      mu_add (f:=fun _ => x) (g:=fun t => y*cos t) (continuous_const.intervalIntegrable _ _)
       ((continuous_const.mul continuous_cos).intervalIntegrable _ _),
      mu_const, mu_cmul y cos, mu_cmul z sin]
  simp [mu, no_cos_bias, no_sin_bias]

theorem shift_mu (f : ℝ → ℝ) (hf : Continuous f) (hp : Function.Periodic f (2*π))
    (a : ℝ) : mu (fun x => f (x-a)) = mu f := by
  have h : (∫ x in (-π-a)..(-π), f x) = ∫ x in (π-a)..π, f x := by
    have he : (fun x => f (x+2*π)) = f := funext (fun x => hp x)
    have h' := intervalIntegral.integral_comp_add_right (a:= -π-a) (b:= -π) f (2*π)
    rw [he, show -π - a + 2*π = π-a by ring, show -π+2*π=π by ring] at h'
    exact h'
  unfold mu
  rw [intervalIntegral.integral_comp_sub_right f a]
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hf.intervalIntegrable (-π-a) (-π)) (hf.intervalIntegrable (-π) (π-a))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hf.intervalIntegrable (-π) (π-a)) (hf.intervalIntegrable (π-a) π)
  rw [← h₁, ← h₂, h, add_comm]

def clip (t x : ℝ) := max (cos x - cos t) 0
def cap (t : ℝ) := (sin t - t*cos t)/π

theorem clip_cont (t : ℝ) : Continuous (clip t) := by unfold clip; fun_prop

theorem clip_period (t : ℝ) : Function.Periodic (clip t) (2*π) := by
  intro x
  simp only [clip, cos_periodic x]

theorem clip_mass (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ π) : mu (clip t) = cap t := by
  have hL : (∫ x in (-π)..(-t), clip t x) = 0 := by
    trans ∫ _ in (-π)..(-t), (0:ℝ)
    · apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by linarith : -π ≤ -t)] at hx
      apply max_eq_right
      apply sub_nonpos.mpr
      rw [← cos_neg x]
      exact cos_le_cos_of_nonneg_of_le_pi ht (by linarith [hx.1]) (by linarith [hx.2])
    simp
  have hR : (∫ x in t..π, clip t x) = 0 := by
    trans ∫ _ in t..π, (0:ℝ)
    · apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le ht'] at hx
      exact max_eq_right (sub_nonpos.mpr (cos_le_cos_of_nonneg_of_le_pi ht hx.2 hx.1))
    simp
  have hI : (∫ x in (-t)..t, clip t x) = 2*(sin t - t*cos t) := by
    trans ∫ x in (-t)..t, cos x - cos t
    · apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by linarith : -t ≤ t)] at hx
      apply max_eq_left
      apply sub_nonneg.mpr
      rw [← cos_abs x]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) ht' (abs_le.mpr hx)
    rw [intervalIntegral.integral_sub (continuous_cos.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), no_cos_bias, intervalIntegral.integral_const,
      smul_eq_mul, sin_neg]
    ring
  unfold mu cap
  rw [← intervalIntegral.integral_add_adjacent_intervals
       ((clip_cont t).intervalIntegrable (-π) (-t)) ((clip_cont t).intervalIntegrable (-t) π),
      ← intervalIntegral.integral_add_adjacent_intervals
       ((clip_cont t).intervalIntegrable (-t) t) ((clip_cont t).intervalIntegrable t π), hL,hI,hR]
  ring

theorem cap_nonneg (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ π) : 0 ≤ cap t := by
  rw [← clip_mass t ht ht', ← mu_const 0]
  exact mu_mono (continuous_const.intervalIntegrable _ _)
    ((clip_cont t).intervalIntegrable _ _) (fun _ => le_max_right _ _)

theorem abs_cos_mu (β : ℝ) : mu (fun x => |cos (x-β)|) = 2/π := by
  have hperiod : Function.Periodic (fun x => |cos x|) (2*π) := by
    intro x; simp only [cos_periodic x]
  rw [shift_mu (fun x => |cos x|) continuous_cos.abs hperiod]
  have he : (fun x => |cos x|) = fun x => 2*clip (π/2) x - cos x := by
    funext x
    simp only [clip, cos_pi_div_two, sub_zero]
    rcases le_total 0 (cos x) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  rw [he, mu_sub (f:=fun x => 2*clip (π/2) x) (g:=cos)
    ((continuous_const.mul (clip_cont _)).intervalIntegrable _ _)
    (continuous_cos.intervalIntegrable _ _), mu_cmul 2 (clip _),
    clip_mass _ (by positivity) (by linarith [pi_pos])]
  simp [cap, mu, no_cos_bias]
  ring

structure Cell where
  q : ℝ → ℝ
  integ : Intg q
  nn : ∀ t, 0 ≤ q t
  one : ∀ t, q t ≤ 1

def wt (q : Cell) := mu q.q
def pr (q : Cell) (b : ℝ) := mu (fun x => q.q x * cos (x-b))
def re (q : Cell) := mu (fun x => q.q x * cos x)
def im (q : Cell) := mu (fun x => q.q x * sin x)

theorem pr_ceiling (q : Cell) (b : ℝ) : pr q b ≤ wt q :=
  mu_mono (q.integ.mul_continuousOn (by fun_prop)) q.integ
    (fun x => mul_le_of_le_one_right (q.nn x) (cos_le_one _))

theorem pr_floor (q : Cell) (b : ℝ) : -wt q ≤ pr q b := by
  have h := mu_mono (f:=fun x => -1*q.q x) (g:=fun x => q.q x*cos (x-b))
    (q.integ.const_mul _) (q.integ.mul_continuousOn (by fun_prop)) (fun x => by
      rw [mul_comm (-1)]
      exact mul_le_mul_of_nonneg_left (neg_one_le_cos _) (q.nn x))
  rw [mu_cmul _ q.q, neg_one_mul] at h
  exact h

theorem soft_sector (q : Cell) (b t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ π) :
    pr q b ≤ cos t * wt q + cap t := by
  have hc : Continuous (fun x => clip t (x-b)) := (clip_cont t).comp (continuous_id.sub continuous_const)
  have po : ∀ x, q.q x * cos (x-b) ≤ cos t * q.q x + clip t (x-b) := by
    intro x
    have hz : q.q x * (cos (x-b)-cos t) ≤ clip t (x-b) := by
      calc
        _ ≤ q.q x * clip t (x-b) := mul_le_mul_of_nonneg_left (le_max_left _ _) (q.nn _)
        _ ≤ _ := mul_le_of_le_one_left (le_max_right _ _) (q.one x)
    linarith
  let g := fun x => cos t * q.q x
  have hg : Intg g := q.integ.const_mul _
  have H := mu_mono (f:=fun x => q.q x*cos (x-b)) (g:=fun x => g x + clip t (x-b))
    (q.integ.mul_continuousOn (by fun_prop)) (hg.add (hc.intervalIntegrable _ _)) po
  rw [mu_add hg (hc.intervalIntegrable _ _), shift_mu (clip t) (clip_cont t) (clip_period t),
      clip_mass _ ht ht'] at H
  unfold g at H
  rw [mu_cmul _ q.q] at H
  exact H

theorem pr_expand (q : Cell) (b : ℝ) : pr q b = re q * cos b + im q * sin b := by
  have he : (fun x => q.q x * cos (x-b)) = fun x =>
      (q.q x * cos x)*cos b + (q.q x * sin x)*sin b := by
    funext x; rw [cos_sub]; ring
  have hr : Intg (fun x => q.q x*cos x) := q.integ.mul_continuousOn continuous_cos.continuousOn
  have hi : Intg (fun x => q.q x*sin x) := q.integ.mul_continuousOn continuous_sin.continuousOn
  rw [pr, he, mu_add (hr.mul_const (cos b)) (hi.mul_const (sin b)),
      mu_mulc (fun x => q.q x*cos x), mu_mulc (fun x => q.q x*sin x)]
  rfl



def eOne (p : Cell) (x : ℝ) := wt p + 2/9 * pr p x

def low (p n : Cell) := min (wt p) (wt n)/2
def total (p n : Cell) := (wt p + wt n)/2

def easy (p n : Cell) := mu (fun x => |(eOne p x - eOne n x)/2|)
def hard (p n : Cell) := π/2 * mu (fun x => |(pr p x - pr n x)/2|)

theorem eOne_cont (p : Cell) : Continuous (eOne p) := by
  unfold eOne
  simp_rw [pr_expand]; fun_prop

theorem easy_decision_bound (p n : Cell) :
    easy p n ≤ total p n - 14/9 * low p n := by
  let f := fun x => total p n - 14/9 * low p n +
       ((re p + re n)/9)*cos x + ((im p + im n)/9)*sin x
  have hf : Continuous f := by unfold f; fun_prop
  have hl : Continuous (fun x => |(eOne p x - eOne n x)/2|) :=
    ((eOne_cont p).sub (eOne_cont n) |>.div_const _).abs
  have h : easy p n ≤ mu f := by
    refine mu_mono (hl.intervalIntegrable _ _) (hf.intervalIntegrable _ _) ?_
    intro x
    have hp := pr_floor p x
    have hn := pr_floor n x
    rw [pr_expand] at hp hn
    simp only [eOne, f, total, low, pr_expand]
    exact abs_le.mpr ⟨by linarith [min_le_left (wt p) (wt n)],
      by linarith [min_le_right (wt p) (wt n)]⟩
  unfold f at h
  rwa [mu_fourier] at h

theorem radial (p n : Cell) :
    ∃ b : ℝ, hard p n = (pr p b + pr n (b+π))/2 := by
  let z : ℂ := ⟨(re p - re n)/2, (im p - im n)/2⟩
  let b := z.arg
  have h₁ : ‖z‖*cos b = (re p-re n)/2 := Complex.norm_mul_cos_arg z
  have h₂ : ‖z‖*sin b = (im p-im n)/2 := Complex.norm_mul_sin_arg z
  have eq : ∀ x, (pr p x - pr n x)/2 = ‖z‖*cos (x-b) := by
    intro x
    rw [pr_expand, pr_expand, cos_sub]
    linear_combination -cos x * h₁ - sin x * h₂
  have eqa : (fun x => |(pr p x - pr n x)/2|) = fun x => ‖z‖*|cos (x-b)| := by
    funext x
    rw [eq, abs_mul, abs_of_nonneg (norm_nonneg _)]
  have nh : pr n (b+π) = -pr n b := by
    rw [pr_expand, pr_expand, cos_add_pi, sin_add_pi]
    ring
  refine ⟨b, ?_⟩
  rw [hard, eqa, mu_cmul ‖z‖ (fun x => |cos (x-b)|), abs_cos_mu,
      nh, ← sub_eq_add_neg, eq, sub_self, cos_zero]
  field_simp

theorem hard_decision_bound (p n : Cell) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ π) :
    hard p n ≤ cos t * total p n + cap t := by
  obtain ⟨b,h⟩ := radial p n
  rw [h, total]
  linarith [soft_sector p b t ht ht', soft_sector n (b+π) t ht ht']

theorem shared_decision_bound (p n : Cell) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ π) :
    hard p n ≤ cos t * total p n + cap t/2 + (1-cos t) * low p n := by
  obtain ⟨b,h⟩ := radial p n
  rw [h, total, low]
  rcases le_total (wt p) (wt n) with hpn | hnp
  · rw [min_eq_left hpn]
    linarith [pr_ceiling p b, soft_sector n (b+π) t ht ht']
  · rw [min_eq_right hnp]
    linarith [soft_sector p b t ht ht', pr_ceiling n (b+π)]

structure Code (m : ℕ) where
  p : Fin m → Cell
  n : Fin m → Cell
  pp : ∀ x, ∑ i, (p i).q x = 1
  nn : ∀ x, ∑ i, (n i).q x = 1

def eScore {m : ℕ} (C : Code m) := ∑ i, easy (C.p i) (C.n i)
def hScore {m : ℕ} (C : Code m) := ∑ i, hard (C.p i) (C.n i)
def minority {m : ℕ} (C : Code m) := ∑ i, low (C.p i) (C.n i)

theorem sum_weights {m : ℕ} (p : Fin m → Cell) (h : ∀ x, ∑ i, (p i).q x = 1) :
    ∑ i, wt (p i) = 1 := by
  simp only [wt, mu, ← Finset.sum_div]
  have he := intervalIntegral.integral_finsetSum (s:=Finset.univ)
    (f:=fun i => (p i).q) (fun i _ => (p i).integ)
  rw [← he, show (fun x => ∑ i, (p i).q x) = fun _ => (1:ℝ) from funext h]
  exact mu_const 1

theorem sum_total {m : ℕ} (C : Code m) : ∑ i, total (C.p i) (C.n i) = 1 := by
  simp only [total, ← Finset.sum_div, Finset.sum_add_distrib, sum_weights C.p C.pp, sum_weights C.n C.nn]
  norm_num

theorem easy_bound {m : ℕ} (C : Code m) : eScore C ≤ 1 - 14/9 * minority C := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => easy_decision_bound (C.p i) (C.n i))
  rw [Finset.sum_sub_distrib, sum_total C, ← Finset.mul_sum] at h
  exact h

theorem hard_bound {m : ℕ} (C : Code m) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ π) :
    hScore C ≤ cos t + (m : ℝ) * cap t := by
  have h := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => hard_decision_bound (C.p i) (C.n i) t ht ht')
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_total C, mul_one, Finset.sum_const,
     Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

theorem shared_bound {m : ℕ} (C : Code m) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ π) :
    hScore C ≤ cos t + (m : ℝ) * (cap t/2) + (1-cos t) * minority C := by
  have h := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => shared_decision_bound (C.p i) (C.n i) t ht ht')
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_total C, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

def sectorScore (m : ℕ) := m * sin (π/m) / π

theorem universal_upper {m : ℕ} (C : Code m) (hm : 0 < m) :
    hScore C ≤ sectorScore m := by
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h := hard_bound C (π/m) (by positivity)
    ((div_le_self pi_pos.le hmr))
  refine h.trans_eq ?_
  rw [sectorScore, cap]
  field_simp
  ring

theorem no_finite_exact {m : ℕ} (C : Code m) (hm : 0 < m) :
    hScore C < 1 := by
  apply lt_of_le_of_lt (universal_upper C hm)
  rw [sectorScore, div_lt_iff₀ pi_pos, one_mul]
  have h : (0:ℝ) < m := by exact_mod_cast hm
  simpa only [mul_div_cancel₀ _ h.ne'] using
    (mul_lt_mul_of_pos_left (sin_lt (div_pos pi_pos h)) h)


end Cst

