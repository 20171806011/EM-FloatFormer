import RouteMenu
import Mathlib.Tactic.IntervalCases

/-! Attaining row tables, BSC menu and all natural ages. -/
noncomputable section
namespace Route

def gain (A B g : ℝ) (p : Port) (a b c d : ℝ) :=
  (A*g*(a+c-(b+d)) + B*(p.u*(a+b)+p.v*(c+d)))/4

theorem one_gain (A B : ℝ) (M : Menu) (p : Port) (hp : p.u+p.v=2*M.neutral) :
    gain A B 1 p 1 1 1 1 = B*M.neutral := by
  unfold gain
  linarith only [congrArg (fun x => B*x) hp]

theorem two_P (A B : ℝ) (M : Menu) (p : Port) (hp : p.u+p.v=2*M.neutral) :
    gain A B 1 p 1 0 1 0 + gain A B (-1) p 0 1 0 1 = B*M.neutral + A := by
  unfold gain
  linarith only [congrArg (fun x => B*x) hp]

theorem two_H (A B : ℝ) (M : Menu) (h l : Port) (hh : h.u=M.hi) (hl : l.v=M.lo) :
    gain A B 1 h 1 1 0 0 + gain A B 1 l 0 0 1 1 = B*M.neutral + B*delta M := by
  unfold gain delta
  rw [hh,hl]
  ring

theorem three_P (A B : ℝ) (M : Menu) (p h l : Port)
    (hp : p.u+p.v=2*M.neutral) (hh : h.u=M.hi) (hl : l.v=M.lo) :
    gain A B 1 p 1 0 1 0 + gain A B (-1) h 0 1 0 0 +
      gain A B (-1) l 0 0 0 1 = B*M.neutral + A + B*delta M/2 := by
  unfold gain delta
  rw [hh,hl]
  linarith only [congrArg (fun x => B*x) hp]

theorem three_H (A B : ℝ) (M : Menu) (h l : Port) (hh : h.u=M.hi) (hl : l.v=M.lo) :
    gain A B 1 h 1 1 0 0 + gain A B 1 l 0 0 1 0 +
      gain A B (-1) l 0 0 0 1 = B*M.neutral + B*delta M + A/2 := by
  unfold gain delta
  rw [hh,hl]
  ring

theorem four_gain (A B : ℝ) (M : Menu) (h l : Port) (hh : h.u=M.hi) (hl : l.v=M.lo) :
    gain A B 1 h 1 0 0 0 + gain A B (-1) h 0 1 0 0 +
      gain A B 1 l 0 0 1 0 + gain A B (-1) l 0 0 0 1 =
      B*M.neutral + A + B*delta M := by
  unfold gain delta
  rw [hh,hl]
  ring

def bsc (r f : ℝ) : Menu :=
  ⟨f, max r f, max r f, by linarith [le_max_right r f]⟩

def response (r f s t : ℝ) := ((r+f)*s + (r-f)*t)/2

theorem bsc_upper (r f s t : ℝ) (hr : 0 ≤ r) (hf : 0 ≤ f)
    (hs : |s|≤1) (ht : |t|≤1) :
    response r f s t ≤ max r f := by
  unfold response
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hs).2 (add_nonneg hr hf)
  rcases le_total f r with h|h
  · rw [max_eq_left h]
    linarith only [h1,mul_le_mul_of_nonneg_left (abs_le.mp ht).2 (sub_nonneg.mpr h)]
  · rw [max_eq_right h]
    linarith only [h1,mul_le_mul_of_nonneg_left (abs_le.mp ht).1 (sub_nonneg.mpr h)]

theorem bsc_allowed (r f s t : ℝ) (hr : 0 ≤ r) (hf : 0 ≤ f)
    (hs : |s|≤1) (ht : |t|≤1) :
    Allowed (bsc r f) ⟨response r f s t,response (-r) f s t⟩ := by
  refine ⟨bsc_upper r f s t hr hf hs ht,?_,?_⟩
  · have step : response (-r) f s t = response r f (-t) (-s) := by unfold response; ring
    change response (-r) f s t ≤ max r f
    rw [step]
    apply bsc_upper r f _ _ hr hf <;> rwa [abs_neg]
  · change response r f s t + response (-r) f s t ≤ 2*f
    unfold response
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hs).2 hf,
      mul_le_mul_of_nonneg_left (abs_le.mp ht).1 hf]

theorem use_pilot (r f : ℝ) :
    response r f 1 (-1) = f ∧ response (-r) f 1 (-1) = f := by
  unfold response; constructor <;> ring

theorem keep_route (r f : ℝ) :
    response r f 1 1 = r ∧ response (-r) f (-1) (-1) = r := by
  unfold response; constructor <;> ring

theorem bsc_delta (r f : ℝ) : delta (bsc r f) = max (r-f) 0 := by
  change (max r f + max r f)/2 - f = max (r-f) 0
  rcases le_total f r with h|h
  · rw [max_eq_left h,max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_right h,max_eq_right (sub_nonpos.mpr h)]
    ring

def age (t : ℕ) : ℝ := (3/4:ℝ)^t
def full (t : ℕ) : ℝ := 11/64 - (49/512)*age t
def three (t : ℕ) : ℝ := 11/64 - (49/1024)*age t

theorem age_decreasing (t : ℕ) : age (t+1) ≤ age t := by
  unfold age
  rw [pow_succ]
  linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 3/4) t]

theorem age_upper {n t : ℕ} (h : n ≤ t) : age t ≤ age n := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => exact (age_decreasing t).trans ih

theorem full_cutoff (t : ℕ) : full t ≤ 1/8 ↔ t ≤ 2 := by
  by_cases ht : t ≤ 2
  · have h := age_upper ht
    unfold full
    norm_num [age] at h ⊢
    constructor
    · intro _; exact ht
    · intro _; linarith
  · have h := age_upper (show 3 ≤ t by omega)
    have hh : 1/8 < full t := by
      unfold full
      norm_num [age] at h ⊢
      linarith
    exact iff_of_false (not_le.mpr hh) ht

theorem three_cutoff (t : ℕ) : three t ≤ 1/8 ↔ t = 0 := by
  by_cases ht : t = 0
  · subst t; norm_num [three,age]
  · have h := age_upper (show 1 ≤ t by omega)
    have hh : 1/8 < three t := by
      unfold three
      norm_num [age] at h ⊢
      linarith
    exact iff_of_false (not_le.mpr hh) ht

theorem values :
    full 1 = 205/2048 ∧ three 1 = 557/4096 ∧
    full 2 = 967/8192 ∧ full 3 = 4309/32768 ∧
    full 6 = 324727/2097152 ∧ (11/64:ℝ) - 49/512 = 39/512 := by
  norm_num [full,three,age]

theorem fresh_dominates (t : ℕ) : delta (bsc (7/8*age t) (7/8)) = 0 := by
  rw [bsc_delta]
  apply max_eq_right
  have h := age_upper (show 0 ≤ t by omega)
  norm_num [age] at h ⊢
  linarith

end Route
