import SeamProbe

open Finset
open scoped Classical
noncomputable section
namespace Seam

theorem four_terms (f : Fin 4 → ℝ) :
    ∑ r, f r = f 0 + f 1 + f 2 + f 3 := by
  rw [sum_fin_eq_sum_range]
  simp [sum_range_succ]

theorem four_cases (r : Fin 4) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega

def twoMass (i : Bool) : Mass 4 where
  p r := if r = 0 then 1/5 else if r = 2 then 1/4 else
    if (r = 1 ↔ i = true) then 1/2 else 1/20
  nn r := by split_ifs <;> norm_num
  total := by cases i <;> norm_num [four_terms]

theorem two_positive (i : Bool) (r : Fin 4) : 0 < (twoMass i).p r := by
  simp only [twoMass]
  split_ifs <;> norm_num

def twoPlant : Kernel Bool (Unit × Fin 4) Unit where
  p i z := (twoMass i).p z.2
  nn i z := (twoMass i).nn z.2
  norm i := by simp [Fintype.sum_prod_type,(twoMass i).total]
  ok _ := True
  loss _ := 0
  peak _ z _ := z.2.val
  empty i z _ e := False.elim ((two_positive i z.2).ne' e)

def twoCode : Channel (Fin 4) Bool := deterministic (fun r => decide (2 ≤ r.val))
def twoLevel (b : Bool) : Fin 4 := if b then 3 else 1

theorem two_peaks : PeakLabel twoCode twoLevel := by
  constructor
  · intro r m h
    have e := (deterministic_pos _ _ _).mp h
    rw [← e]
    rcases four_cases r with rfl|rfl|rfl|rfl <;> decide
  · intro m _
    cases m <;> apply (deterministic_pos _ _ _).mpr <;> decide

theorem separate_price (i : Bool) (e : ℝ) :
    TierPrice (twoMass i) (two_positive i) twoCode e ↔ 1/4 ≤ e := by
  rw [tier_formula _ _ _ _ two_peaks]
  have a (j : Fin 4) :
      below (twoMass i) j.val - below (imageMass (twoMass i) twoCode twoLevel) j.val =
        if j = 1 then 1/5 else if j = 3 then 1/4 else 0 := by
    rw [image_below]
    rcases four_cases j with rfl|rfl|rfl|rfl <;> cases i <;>
      norm_num [below,twoMass,twoCode,deterministic,labelMass,twoLevel,Fintype.sum_bool,four_terms]
  simp only [a]
  constructor
  · intro h
    simpa using h 3
  · intro h j
    split_ifs <;> linarith

theorem two_redraw (G : Channel Bool (Fin 4)) (i : Bool) (x : Unit) (s : Fin 4) :
    redraw twoPlant twoCode G i (x,s) =
      if i then 7/10*G.p false s + 3/10*G.p true s
      else 1/4*G.p false s + 3/4*G.p true s := by
  cases i <;> norm_num [redraw,twoPlant,twoMass,twoCode,deterministic,
    Fintype.sum_bool,four_terms] <;> ring

theorem two_safety (G : Channel Bool (Fin 4)) :
    LedgerSafe twoPlant twoCode G ↔ G.p false 0 = 0 ∧ G.p true 3 = 1 := by
  constructor
  · intro h
    constructor
    · apply le_antisymm _ (G.nn _ _)
      by_contra! pos
      have c := (h false 0 pos 1 ((deterministic_pos _ _ _).mpr (by decide))
        false () (two_positive _ _)).2 ()
      change (1 : Fin 4).val ≤ (0 : Fin 4).val at c
      omega
    · apply point_mass
      intro s pos
      have c := (h true s pos 3 ((deterministic_pos _ _ _).mpr (by decide))
        false () (two_positive _ _)).2 ()
      change (3 : Fin 4).val ≤ s.val at c
      omega
  · rintro ⟨h0,h3⟩ m s hs r hr i x _
    refine ⟨two_positive _ _,?_⟩
    intro d
    change r.val ≤ s.val
    have bound := two_peaks.1 r m hr
    cases m
    · change r ≤ 1 at bound
      have ne : s ≠ 0 := by intro e;rw [e,h0] at hs;exact lt_irrefl _ hs
      omega
    have t := G.rows true
    rw [four_terms,h3] at t
    rcases four_cases s with rfl|rfl|rfl|rfl
    · linarith [G.nn true 1,G.nn true 2]
    · linarith [G.nn true 0,G.nn true 2]
    · linarith [G.nn true 0,G.nn true 1]
    omega

theorem shared_lower (G : Channel Bool (Fin 4)) (safe : LedgerSafe twoPlant twoCode G)
    (e : ℝ) (win : ∀ i, variation (redraw twoPlant twoCode G i) (twoPlant.p i) ≤ e) :
    63/190 ≤ e := by
  obtain ⟨h0,h3⟩ := (two_safety G).mp safe
  have x := (test_le_variation _ _ (fun z : Unit × Fin 4 =>
      if z.2 = 1 ∨ z.2 = 3 then 1 else 0) (fun _ => by split <;> norm_num)).trans (win false)
  have y := (test_le_variation _ _ (fun z : Unit × Fin 4 =>
      if z.2 = 2 ∨ z.2 = 3 then 1 else 0) (fun _ => by split <;> norm_num)).trans (win true)
  have row := G.rows false
  rw [four_terms,h0] at row
  simp only [Fintype.sum_prod_type,Fintype.sum_unique,four_terms,
    two_redraw] at x y
  norm_num [twoPlant,twoMass,h3] at x y
  linarith [G.nn true 1,G.nn true 2,G.nn false 3]

def sharedRead : Channel Bool (Fin 4) where
  p b s := if b then (if s = 3 then 1 else 0) else
    if s = 1 then 10/19 else if s = 2 then 9/19 else 0
  nn b s := by split_ifs <;> norm_num
  rows b := by cases b <;> norm_num [four_terms]

theorem shared_exact (e : ℝ) :
    ContextMargin (freeGate Unit (Fin 4) Unit) (decoded twoPlant twoCode Set.univ) {twoPlant} e ↔
      63/190 ≤ e := by
  rw [price_iff _ (fun _ => trivial)]
  constructor
  · rintro ⟨G,hs,hv⟩
    exact shared_lower G hs e hv
  · intro h
    refine ⟨sharedRead,(two_safety _).mpr ⟨rfl,rfl⟩,fun i => le_trans (le_of_eq ?_) h⟩
    simp only [variation,Fintype.sum_prod_type,Fintype.sum_unique,
      four_terms,two_redraw]
    cases i <;> norm_num [twoPlant,twoMass,sharedRead,max_def]

/-- A single family of threshold probes suffices for both starts at excess 1/4.
At the same budget the richer universal suffix test is impossible. -/
theorem prices_incomplete {η g : ℝ} (hg : 0 < g) :
    (∃ P : Fin 4 → ProbePlan Bool, ∀ i k, Budgeted twoCode k (P k) ∧
      ProbeRisk (twoMass i) twoCode η g (P k) ≤ fullRisk (twoMass i) η g k + (1/4)*g) ∧
    ¬ContextMargin (freeGate Unit (Fin 4) Unit) (decoded twoPlant twoCode Set.univ) {twoPlant} (1/4) := by
  refine ⟨⟨thresholdProbe twoLevel,fun i k => ⟨threshold_safe _ _ two_peaks k,?_⟩⟩,?_⟩
  · have h := (tier_formula _ _ _ _ two_peaks _).mp ((separate_price i _).mpr le_rfl) k
    rw [threshold_risk]
    unfold fullRisk
    linarith [mul_le_mul_of_nonneg_right h hg.le]
  · rw [shared_exact]
    norm_num

end Seam

#print axioms Seam.four_terms
#print axioms Seam.four_cases
#print axioms Seam.two_positive
#print axioms Seam.two_peaks
#print axioms Seam.separate_price
#print axioms Seam.two_redraw
#print axioms Seam.two_safety
#print axioms Seam.shared_lower
#print axioms Seam.shared_exact
#print axioms Seam.prices_incomplete
