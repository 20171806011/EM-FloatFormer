import CarryDelay

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n m r s : ℕ} [NeZero n] {x d : ℝ} {menu : Pair Bool → Prop}

theorem delay_high (e : n = r+m) (z : s < min r m) (l : 0 ≤ x) (i : Fin n) :
    (2/3+x)*(1-delayCap e z i)-(1/3+x)*(1-cdf (geometricRow n) i) ≤
      1/3+splitPrice n r s x := by
  have b : omitPrice n x (r+s-1) ≤ splitPrice n r s x := le_max_right _ _
  have a : 0 ≤ 2/3+x := by linarith
  rcases lt_or_ge i.val (r-s) with w|w
  · have u : (1/3+x)*cdf (geometricRow n) i ≤ splitPrice n r s x :=
      (front_total i).symm.trans_le ((front_mono n l w).trans (le_max_left _ _))
    have v : 0 ≤ delayCap e z i := capacity_nn _ _ _ _ _
    linarith only [u,mul_nonneg a v]
  rcases lt_or_ge i.val (r+s) with y|y
  · have u := mul_le_mul_of_nonneg_left (delay_middle e z i w y) a
    have v := (omit_mono n l (show i.val ≤ r+s-1 by omega)).trans b
    linarith only [u,v,missing_charge x i]
  have u := mul_le_mul_of_nonneg_left (delay_late e z i y) a
  linarith only [u,cdf_nn (geometricRow n) i, (omit_pos n l _).le.trans b]

theorem delay_low (e : n = r+m) (z : s < min r m) (l : 0 ≤ x)
    (h : x < 1/3) (i : Fin n) :
    (1/3-x)*(1-delayCap e z i)-(2/3-x)*(1-cdf (geometricRow n) i) ≤ 0 := by
  by_cases p : i = topI (uniform n)
  · rw [p,cdf_top]
    have f := mul_le_mul_of_nonneg_left (delay_full e z) (sub_nonneg.mpr h.le)
    linarith only [f]
  have f := mt (last_rank i).mpr p
  unfold rank at f
  have k := mul_le_mul_of_nonneg_left (geometric_half i (by omega))
    (show 0 ≤ 2/3-x by linarith)
  have g : 0 ≤ delayCap e z i := capacity_nn _ _ _ _ _
  linarith only [k,mul_nonneg (sub_nonneg.mpr h.le) g,l]

theorem delay_attain (e : n = r+m) (z : s < min r m) :
    let q := geometricRow n
    Feasible q fare 0 (fun p => ∀ (x : ℝ) (l : 0 ≤ x) (h : x < 1/3),
      premium (⟨p,q⟩ : Pair _) (shifted x l h) ≤ splitPrice n r s x) (Fin m) := by
  intro q
  obtain ⟨f,G,_,a,g,_⟩ := best_thresholds fare_mono geometric_pos (delay_ready e z)
  refine ⟨pureLaw ∘ f,G,a,?_⟩
  intro x l h
  have b : 0 ≤ splitPrice n r s x := (omit_pos n l _).le.trans (le_max_right _ _)
  have t := weighted_above g geometric_pos (by linarith : 0 < 2/3+x)
    (by linarith : 0 ≤ 1/3+splitPrice n r s x) (by linarith : 2/3+x-(1/3+x) ≤ _)
    (delay_high e z l)
  have u := weighted_above g geometric_pos (by linarith : 0 < 1/3-x)
    (le_refl 0) (by linarith : 1/3-x-(2/3-x) ≤ _) (delay_low e z l h)
  rw [premium,shift_fixed,shift_tv]
  linarith only [t,u]

/-- Exact at every smaller width and every shift, with an arbitrary
hidden family contained in the window and including its endpoint. -/
theorem entire_curve (e : n = r+m) (a : 0 < m) (b : 0 < r)
    (l : 0 ≤ x) (h : x < 1/3)
    (incl : menu (shifted x l h)) (inside : ∀ C, menu C → InWindow x C) (d : ℝ) :
    ReportBudget (geometricRow n) fare 0 menu (fun _ => 1/3+d) (Fin m) ↔
      ∃ s, s < min r m ∧ splitPrice n r s x ≤ d := by
  refine ⟨report_lower e a b l h incl,?_⟩
  rintro ⟨s,z,k⟩
  rw [report_equivalent geometric_pos fare_strict]
  obtain ⟨F,G,t,y⟩ := delay_attain e z
  refine ⟨F,G,t,fun C w _ => ?_⟩
  obtain ⟨v,p,q,u,rfl⟩ := inside C w
  have g := (y v p q).trans ((split_shift n r s u).trans k)
  rw [premium,shift_tv] at g
  linarith only [g]

theorem deterministic_curve (e : n = r+m) (a : 0 < m) (b : 0 < r)
    (l : 0 ≤ x) (h : x < 1/3)
    (incl : menu (shifted x l h)) (inside : ∀ C, menu C → InWindow x C) (d : ℝ) :
    PureBudget (geometricRow n) fare 0 menu (fun _ => 1/3+d) (Fin m) ↔
      ∃ s, s < min r m ∧ splitPrice n r s x ≤ d :=
  (pure_reports _ _ _).trans (entire_curve e a b l h incl inside d)

end Carry

#print axioms Carry.delay_high
#print axioms Carry.delay_low
#print axioms Carry.delay_attain
#print axioms Carry.entire_curve
#print axioms Carry.deterministic_curve
