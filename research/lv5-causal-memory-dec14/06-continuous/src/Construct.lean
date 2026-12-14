import Gates
import Mathlib.Algebra.BigOperators.Fin

/-!
Explicit deterministic encoders on angular intervals, for any positive number
of names. The shared controller splits signs; a coherent-only controller folds
negative signs by half a turn before the same sector quantization.
-/
noncomputable section
namespace Cst
open Real MeasureTheory Set
open scoped Interval

def emptyCell : Cell :=
  ⟨fun _ => 0, continuous_const.intervalIntegrable _ _, fun _ => le_rfl, fun _ => zero_le_one⟩

theorem all_square (q : Cell) : 0 ≤ wt q := by
  rw [wt, ← mu_const 0]
  exact mu_mono (continuous_const.intervalIntegrable _ _) q.integ q.nn

theorem ez_pure (p : Cell) : easy p emptyCell = wt p / 2 := by
  have hp : ∀ x, 0 ≤ eOne p x := by
    intro x
    rw [eOne]
    linarith [pr_floor p x, all_square p]
  have he : ∀ x, eOne emptyCell x = 0 := by
    intro x
    simp [eOne, pr, wt, emptyCell, mu]
  have heq : (fun x => |(eOne p x - eOne emptyCell x)/2|) =
      fun x => wt p/2 + (re p/9)*cos x + (im p/9)*sin x := by
    funext x
    rw [he, sub_zero, abs_of_nonneg (div_nonneg (hp x) (by norm_num)), eOne, pr_expand]
    ring
  rw [easy, heq, mu_fourier]

theorem ez_symm (p n : Cell) : easy p n = easy n p := by
  unfold easy
  congr 1
  funext x
  rw [abs_div, abs_div, abs_sub_comm]

theorem h_symm (p n : Cell) : hard p n = hard n p := by
  unfold hard
  congr 2
  funext x
  rw [abs_div, abs_div, abs_sub_comm]

theorem h_at (p n : Cell) (x : ℝ) : (pr p x - pr n x)/2 ≤ hard p n := by
  let z : ℂ := ⟨(re p - re n)/2, (im p - im n)/2⟩
  let b := z.arg
  have h₁ : ‖z‖*cos b = (re p-re n)/2 := Complex.norm_mul_cos_arg z
  have h₂ : ‖z‖*sin b = (im p-im n)/2 := Complex.norm_mul_sin_arg z
  have eq : ∀ y, (pr p y - pr n y)/2 = ‖z‖*cos (y-b) := by
    intro y
    rw [pr_expand, pr_expand, cos_sub]
    linear_combination -cos y * h₁ - sin y * h₂
  have eqa : (fun y => |(pr p y - pr n y)/2|) = fun y => ‖z‖*|cos (y-b)| := by
    funext y
    rw [eq, abs_mul, abs_of_nonneg (norm_nonneg _)]
  rw [hard, eqa, mu_cmul ‖z‖ (fun y => |cos (y-b)|), abs_cos_mu, eq]
  rw [show π/2*(‖z‖*(2/π)) = ‖z‖ by field_simp]
  exact mul_le_of_le_one_right (norm_nonneg _) (cos_le_one _)

def staircase (m k : ℕ) := -π + 2*π*k/m

theorem stair_step (m k : ℕ) : staircase m (k+1) = staircase m k + 2*(π/m) := by
  unfold staircase
  push_cast; ring

theorem stair_zero (m : ℕ) : staircase m 0 = -π := by simp [staircase]

theorem stair_end (m : ℕ) (hm : 0 < m) : staircase m m = π := by
  unfold staircase
  field_simp; ring

theorem stair_mono (m : ℕ) : Monotone (staircase m) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [stair_step]
  exact le_add_of_nonneg_right (by positivity)

def cut (m k : ℕ) (x : ℝ) :=
  if k=0 then (0:ℝ) else if k=m then 1 else if x ≤ staircase m k then 1 else 0

theorem cut_int (m k : ℕ) : Intg (cut m k) := by
  have h : Antitone (cut m k) := by
    intro x y hxy
    unfold cut
    split_ifs <;> linarith
  exact h.intervalIntegrable

theorem cut_order (m : ℕ) (i : Fin m) (x : ℝ) :
    0 ≤ cut m (i.val+1) x - cut m i.val x ∧ cut m (i.val+1) x - cut m i.val x ≤ 1 := by
  have hi := i.isLt
  have h := stair_mono m (Nat.le_succ i.val)
  simp only [cut, Nat.succ_ne_zero, hi.ne, ite_false]
  split_ifs <;> constructor <;> linarith

def sector (m : ℕ) (i : Fin m) : Cell where
  q x := cut m (i.val+1) x - cut m i.val x
  integ := (cut_int _ _).sub (cut_int _ _)
  nn x := (cut_order _ _ x).1
  one x := (cut_order _ _ x).2

theorem sectors_cover (m : ℕ) (hm : 0 < m) (x : ℝ) :
    ∑ i, (sector m i).q x = 1 := by
  change ∑ i : Fin m, (cut m (i.val+1) x - cut m i.val x) = 1
  rw [← Finset.sum_range (n:=m) (fun i => cut m (i+1) x - cut m i x)]
  rw [Finset.sum_range_sub (fun i => cut m i x)]
  simp [cut, hm.ne']

theorem cut_integral (m k : ℕ) (hm : 0 < m) (hk : k ≤ m) (f : ℝ → ℝ) :
    (∫ x in (-π)..π, cut m k x * f x) = ∫ x in (-π)..staircase m k, f x := by
  have h : staircase m k ∈ Icc (-π) π :=
    ⟨(stair_zero m).symm.le.trans (stair_mono m (Nat.zero_le _)),
     (stair_mono m hk).trans (stair_end m hm).le⟩
  rw [← intervalIntegral.integral_indicator (μ:=volume) (f:=f) h]
  apply intervalIntegral.integral_congr_Ioo_of_le (by linarith [pi_pos])
  intro x hx
  by_cases h0 : k=0
  · subst k
    simp [cut, Set.indicator, stair_zero, not_le.mpr hx.1]
  by_cases he : k=m
  · subst k
    simp [cut, Set.indicator, stair_end m hm, hm.ne', hx.2.le]
  simp [cut, Set.indicator, h0, he]

theorem sector_projection (m : ℕ) (hm : 0 < m) (i : Fin m) :
    pr (sector m i) (staircase m i.val + π/m) = sin (π/m)/π := by
  let B := staircase m i.val + π/m
  let f := fun x => cos (x-B)
  have hf : Continuous f := by unfold f; fun_prop
  have he : (fun x => (sector m i).q x * f x) = fun x =>
      cut m (i.val+1) x*f x - cut m i.val x*f x := by
    funext x; exact sub_mul _ _ _
  change (∫ x in (-π)..π, (sector m i).q x * f x)/(2*π) = _
  rw [he, intervalIntegral.integral_sub
    ((cut_int m (i.val+1)).mul_continuousOn hf.continuousOn)
    ((cut_int m i.val).mul_continuousOn hf.continuousOn),
    cut_integral m _ hm i.isLt, cut_integral m _ hm i.isLt.le]
  unfold f
  rw [intervalIntegral.integral_comp_sub_right cos B,
    intervalIntegral.integral_comp_sub_right cos B, no_cos_bias, no_cos_bias,
    stair_step, show staircase m i.val + 2*(π/m) - B = π/m by unfold B; ring,
    show staircase m i.val - B = -(π/m) by unfold B; ring, sin_neg]
  ring

def turn (x : ℝ) := if x ≤ 0 then x+π else x-π

theorem turn_integrable {f : ℝ → ℝ} (hf : Intg f) : Intg (fun x => f (turn x)) := by
  have h0 : -π ≤ (0:ℝ) := by linarith [pi_pos]
  have h1 : (0:ℝ) ≤ π := pi_pos.le
  obtain ⟨hL,hR⟩ := (IntervalIntegrable.trans_iff (b:=0) (by
    rw [uIcc_of_le (h0.trans h1)]
    exact ⟨h0,h1⟩)).mp hf
  have hl : IntervalIntegrable (fun x => f (x+π)) volume (-π) 0 := by
    simpa using hR.comp_add_right π
  have hr : IntervalIntegrable (fun x => f (x-π)) volume 0 π := by
    simpa using hL.comp_sub_right π
  refine IntervalIntegrable.trans (b:=0) (hl.congr_uIoo ?_) (hr.congr_uIoo ?_)
  · intro x hx
    rw [uIoo_of_le h0] at hx
    simp [turn,hx.2.le]
  · intro x hx
    rw [uIoo_of_le h1] at hx
    simp [turn,not_le.mpr hx.1]

theorem turn_preserves {f : ℝ → ℝ} (hf : Intg f) : mu (fun x => f (turn x)) = mu f := by
  have h0 : -π ≤ (0:ℝ) := by linarith [pi_pos]
  have h1 : (0:ℝ) ≤ π := pi_pos.le
  have h : (0:ℝ) ∈ [[-π,π]] := by
    rw [uIcc_of_le (h0.trans h1)]; exact ⟨h0,h1⟩
  obtain ⟨hL,hR⟩ := (IntervalIntegrable.trans_iff h).mp hf
  obtain ⟨hl,hr⟩ := (IntervalIntegrable.trans_iff h).mp (turn_integrable hf)
  have hl' : (∫ x in (-π)..0, f (turn x)) = ∫ x in 0..π, f x := by
    trans ∫ x in (-π)..0, f (x+π)
    · apply intervalIntegral.integral_congr_Ioo_of_le h0
      intro x hx; simp [turn,hx.2.le]
    rw [intervalIntegral.integral_comp_add_right f π]; simp
  have hr' : (∫ x in (0:ℝ)..π, f (turn x)) = ∫ x in (-π)..0, f x := by
    trans ∫ x in (0:ℝ)..π, f (x-π)
    · apply intervalIntegral.integral_congr_Ioo_of_le h1
      intro x hx; simp [turn,not_le.mpr hx.1]
    rw [intervalIntegral.integral_comp_sub_right f π]; simp
  unfold mu
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr,
    ← intervalIntegral.integral_add_adjacent_intervals hL hR, hl', hr', add_comm]

def negate (p : Cell) : Cell :=
  ⟨fun x => p.q (turn x), turn_integrable p.integ, fun _ => p.nn _, fun _ => p.one _⟩

theorem pr_negate (p : Cell) (b : ℝ) : pr (negate p) b = -pr p b := by
  have h : Intg (fun x => p.q x*cos (x-b)) := p.integ.mul_continuousOn (by fun_prop)
  have he : (fun x => (negate p).q x*cos (x-b)) =
      fun x => -1*(p.q (turn x)*cos (turn x-b)) := by
    funext x
    have hc : cos (turn x-b) = -cos (x-b) := by
      unfold turn; split
      · rw [show x+π-b=x-b+π by ring, cos_add_pi]
      · rw [show x-π-b=x-b-π by ring, cos_sub_pi]
    rw [hc]; simp [negate]
  unfold pr
  rw [he, mu_cmul (-1) (fun x => p.q (turn x)*cos (turn x-b)),
    turn_preserves h, neg_one_mul]


def folded (m : ℕ) (hm : 0 < m) : Code m where
  p := sector m
  n i := negate (sector m i)
  pp := sectors_cover m hm
  nn x := sectors_cover m hm (turn x)

theorem folded_attains (m : ℕ) (hm : 0 < m) : hScore (folded m hm) = sectorScore m := by
  apply le_antisymm (universal_upper _ hm)
  have hp : ∀ i : Fin m, sin (π/m)/π ≤ hard (sector m i) (negate (sector m i)) := by
    intro i
    have h := h_at (sector m i) (negate (sector m i)) (staircase m i.val + π/m)
    rw [pr_negate, sector_projection m hm i] at h
    linarith
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hp i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc] at hs
  exact hs

theorem sharp_H (m : ℕ) (hm : 0 < m) :
    (∀ C : Code m, hScore C ≤ sectorScore m) ∧ (∃ C : Code m, hScore C = sectorScore m) :=
  ⟨fun C => universal_upper C hm, folded m hm, folded_attains m hm⟩

def marked (m : ℕ) (hm : 0 < m) : Code (m + m) where
  p := Fin.append (sector m) (fun _ : Fin m => emptyCell)
  n := Fin.append (fun _ : Fin m => emptyCell) (sector m)
  pp x := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    simp [sectors_cover m hm, emptyCell]
  nn x := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    simp [sectors_cover m hm, emptyCell]

theorem marked_easy (m : ℕ) (hm : 0 < m) : eScore (marked m hm) = 1 := by
  rw [eScore,Fin.sum_univ_add]
  simp only [marked, Fin.append_left, Fin.append_right,
    ez_symm emptyCell, ez_pure, ← Finset.sum_div, sum_weights _ (sectors_cover m hm)]
  norm_num

theorem marked_hard (m : ℕ) (hm : 0 < m) : sectorScore m ≤ hScore (marked m hm) := by
  have hp : ∀ i : Fin m, sin (π/m)/π/2 ≤ hard (sector m i) emptyCell := by
    intro i
    have h := h_at (sector m i) emptyCell (staircase m i.val + π/m)
    rw [sector_projection m hm i, show pr emptyCell (staircase m i.val + π/m)=0 by
      simp [pr,emptyCell,mu] ] at h
    simpa using h
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hp i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  rw [hScore,Fin.sum_univ_add]
  simp only [marked, Fin.append_left, Fin.append_right, h_symm emptyCell]
  rw [sectorScore]
  rw [← mul_div_assoc, ← mul_div_assoc] at hs
  linarith

theorem marked_optimal_given_exact_E (m : ℕ) (hm : 0 < m) (C : Code (m+m)) (he : 1 ≤ eScore C) :
    hScore C ≤ sectorScore m := by
  have hl : minority C ≤ 0 := by linarith [easy_bound C]
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h := shared_bound C (π/m) (by positivity) (div_le_self pi_pos.le hmr)
  have hp := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (cos_le_one (π/m))) hl
  have heq : cos (π/m) + ((m+m:ℕ):ℝ)*(cap (π/m)/2) = sectorScore m := by
    rw [cap, sectorScore]
    push_cast; field_simp; ring
  linarith

theorem shared_exact_H (m : ℕ) (hm : 0 < m) :
    hScore (marked m hm) = sectorScore m := by
  exact le_antisymm (marked_optimal_given_exact_E m hm _ (marked_easy m hm).ge) (marked_hard m hm)

theorem polarity_is_blind_H : hScore (marked 1 (by decide)) = 0 := by
  rw [shared_exact_H]
  simp [sectorScore]

theorem sharp_248 :
    ((∃ C : Code 2, 9/10 ≤ eScore C) ∧
      (∀ (m : ℕ) (C : Code m), 9/10 ≤ eScore C → 2 ≤ m)) ∧
    ((∃ C : Code 4, 9/10 ≤ hScore C) ∧
      (∀ (m : ℕ) (C : Code m), 9/10 ≤ hScore C → 4 ≤ m)) ∧
    ((∃ C : Code 8, 9/10 ≤ eScore C ∧ 9/10 ≤ hScore C) ∧
      (∀ (m : ℕ) (C : Code m), 9/10 ≤ eScore C → 9/10 ≤ hScore C → 8 ≤ m)) := by
  refine ⟨⟨⟨marked 1 (by decide), ?_⟩, fun _ C => easy_needed C⟩,
    ⟨⟨folded 4 (by decide), ?_⟩, ?_⟩,
    ⟨⟨marked 4 (by decide), ?_, ?_⟩, fun _ C => mixed_necessary C⟩⟩
  · rw [marked_easy]; norm_num
  · rw [folded_attains]; exact h_four_witness.le
  · intro m C hh
    by_contra h
    exact (h_three_ceiling C (by omega)).not_ge hh
  · rw [marked_easy]; norm_num
  · exact h_four_witness.le.trans (marked_hard 4 (by decide))

end Cst

