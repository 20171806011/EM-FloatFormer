import Shared

namespace Q9PhysicalSwitch
open Finset
noncomputable section

variable {I : Type*} [Fintype I]

def massBox (lo hi w : I→ℝ) : Prop :=
  (∀ i, lo i≤w i ∧ w i≤hi i) ∧ (∑ i, w i)=1

def orderedFill (lo hi g v : I→ℝ) (cut : ℝ) : Prop :=
  (∀ i, g i<cut → v i=hi i) ∧ (∀ i, cut<g i → v i=lo i)

theorem ordered_fill_minimizes (lo hi g v w : I→ℝ) (cut : ℝ)
    (hv : massBox lo hi v) (hw : massBox lo hi w) (hf : orderedFill lo hi g v cut) :
    total v g ≤ total w g := by
  have hmass : (∑ i, (w i-v i))=0 := by
    rw [sum_sub_distrib,hw.2,hv.2,sub_self]
  have hterm (i : I) : 0≤(w i-v i)*(g i-cut) := by
    rcases lt_trichotomy (g i) cut with h|h|h
    · rw [hf.1 i h]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hw.1 i).2) (sub_nonpos.mpr h.le)
    · rw [h,sub_self,mul_zero]
    · rw [hf.2 i h]
      exact mul_nonneg (sub_nonneg.mpr (hw.1 i).1) (sub_nonneg.mpr h.le)
  have hcut : (∑ i, (w i-v i)*cut)=0 := by rw [←sum_mul,hmass,zero_mul]
  have he : (∑ i, (w i-v i)*(g i-cut))=total w g-total v g := by
    simp only [mul_sub,sum_sub_distrib,hcut,sub_zero]
    unfold total
    simp_rw [sub_mul,sum_sub_distrib]
  have ho : 0≤∑ i, (w i-v i)*(g i-cut) := sum_nonneg (fun i _ => hterm i)
  rw [he] at ho
  exact sub_nonneg.mp ho

theorem ordered_fill_maximizes (lo hi g v w : I→ℝ) (cut : ℝ)
    (hv : massBox lo hi v) (hw : massBox lo hi w)
    (hf : orderedFill lo hi (fun i => -g i) v cut) :
    total w g ≤ total v g := by
  have H := ordered_fill_minimizes lo hi (fun i => -g i) v w cut hv hw hf
  simp only [total,mul_neg,sum_neg_distrib,neg_le_neg_iff] at H
  exact H

def corner (r : ℝ) (b : Bool) : ℝ := if b then r else -r

theorem corner_feasible (r : ℝ) (b : Bool) (hr : 0≤r) :
    -r≤corner r b ∧ corner r b≤r := by
  cases b <;> simp [corner] <;> linarith

theorem adverse_is_corner (r a : ℝ) : ∃ b, corner r b = adverse r a := by
  by_cases h : 0≤a
  · exact ⟨false,by simp [corner,adverse,h]⟩
  · exact ⟨true,by simp [corner,adverse,h]⟩

theorem favorable_is_corner (r a : ℝ) : ∃ b, corner r b = -(adverse r a) := by
  by_cases h : 0≤a
  · exact ⟨true,by simp [corner,adverse,h]⟩
  · exact ⟨false,by simp [corner,adverse,h]⟩

def adjusted (g dx dy : I→ℝ) (x y : ℝ) (i : I) : ℝ := g i+dx i*x+dy i*y

theorem four_corner_necessary_sufficient (lo hi gl gu dx dy : I→ℝ) (rx ry : ℝ)
    (wc : Bool→Bool→I→ℝ) (cut : Bool→Bool→ℝ)
    (hlo : ∀ i, 0≤lo i) (hlu : ∀ i, gl i≤gu i) (hrx : 0≤rx) (hry : 0≤ry)
    (hwc : ∀ b c, massBox lo hi (wc b c))
    (hsorted : ∀ b c, orderedFill lo hi (adjusted gl dx dy (corner rx b) (corner ry c))
      (wc b c) (cut b c)) :
    (∀ (w g : I→ℝ) x y, massBox lo hi w → (∀ i, gl i≤g i ∧ g i≤gu i) →
      (-rx≤x ∧ x≤rx) → (-ry≤y ∧ y≤ry) → 0<utility w g dx dy x y) ↔
    (∀ b c, 0<utility (wc b c) gl dx dy (corner rx b) (corner ry c)) := by
  constructor
  · intro H b c
    exact H _ _ _ _ (hwc b c) (fun i=>⟨le_rfl,hlu i⟩) (corner_feasible rx b hrx)
      (corner_feasible ry c hry)
  · intro H w g x y hw hG hx hy
    obtain ⟨b,eB⟩ := adverse_is_corner rx (total w dx)
    obtain ⟨c,eC⟩ := adverse_is_corner ry (total w dy)
    have a := ordered_fill_minimizes lo hi _ (wc b c) w (cut b c) (hwc b c) hw (hsorted b c)
    change utility (wc b c) gl dx dy (corner rx b) (corner ry c) ≤
      utility w gl dx dy (corner rx b) (corner ry c) at a
    have aa : utility (wc b c) gl dx dy (corner rx b) (corner ry c) ≤ lower w gl dx dy rx ry := by
      rw [←lower_attained w gl dx dy rx ry,←eB,←eC]
      exact a
    have e := utility_lower w gl g dx dy rx ry x y
      (fun i=>le_trans (hlo i) (hw.1 i).1) (fun i=>(hG i).1) hx hy
    exact lt_of_lt_of_le (H b c) (le_trans aa e)

def min4 (z : Bool→Bool→ℝ) : ℝ :=
  min (min (z false false) (z false true)) (min (z true false) (z true true))

def max4 (z : Bool→Bool→ℝ) : ℝ :=
  max (max (z false false) (z false true)) (max (z true false) (z true true))

theorem min4_le_case (z : Bool→Bool→ℝ) (b c : Bool) : min4 z ≤ z b c := by
  cases b <;> cases c
  · exact le_trans (min_le_left ..) (min_le_left ..)
  · exact le_trans (min_le_left ..) (min_le_right ..)
  · exact le_trans (min_le_right ..) (min_le_left ..)
  · exact le_trans (min_le_right ..) (min_le_right ..)

theorem case_le_max4 (z : Bool→Bool→ℝ) (b c : Bool) : z b c ≤ max4 z := by
  cases b <;> cases c
  · exact le_trans (le_max_left ..) (le_max_left ..)
  · exact le_trans (le_max_right ..) (le_max_left ..)
  · exact le_trans (le_max_left ..) (le_max_right ..)
  · exact le_trans (le_max_right ..) (le_max_right ..)

theorem exact_corner_lower_attainment (z : Bool→Bool→ℝ) :
    ∃ b c, min4 z = z b c := by
  unfold min4
  rcases min_choice (min (z false false) (z false true)) (min (z true false) (z true true)) with h|h
  · rw [h]
    rcases min_choice (z false false) (z false true) with ha|ha
    · exact ⟨false,false,ha⟩
    · exact ⟨false,true,ha⟩
  · rw [h]
    rcases min_choice (z true false) (z true true) with ha|ha
    · exact ⟨true,false,ha⟩
    · exact ⟨true,true,ha⟩

theorem exact_corner_upper_attainment (z : Bool→Bool→ℝ) :
    ∃ b c, max4 z = z b c := by
  unfold max4
  rcases max_choice (max (z false false) (z false true)) (max (z true false) (z true true)) with h|h
  · rw [h]
    rcases max_choice (z false false) (z false true) with ha|ha
    · exact ⟨false,false,ha⟩
    · exact ⟨false,true,ha⟩
  · rw [h]
    rcases max_choice (z true false) (z true true) with ha|ha
    · exact ⟨true,false,ha⟩
    · exact ⟨true,true,ha⟩

theorem global_envelope_given_fill (lo hi gl gu dx dy : I→ℝ) (rx ry : ℝ)
    (wc wu : Bool→Bool→I→ℝ) (cut cu : Bool→Bool→ℝ)
    (hlo : ∀ i, 0≤lo i)
    (hc : ∀ b c, massBox lo hi (wc b c))
    (hu : ∀ b c, massBox lo hi (wu b c))
    (hs : ∀ b c, orderedFill lo hi (adjusted gl dx dy (corner rx b) (corner ry c))
      (wc b c) (cut b c))
    (ht : ∀ b c, orderedFill lo hi (fun i=>-(adjusted gu dx dy (corner rx b) (corner ry c) i))
      (wu b c) (cu b c))
    (w g : I→ℝ) (x y : ℝ) (hw : massBox lo hi w) (hG : ∀ i, gl i≤g i ∧ g i≤gu i)
    (hx : -rx≤x ∧ x≤rx) (hy : -ry≤y ∧ y≤ry) :
    min4 (fun b c=>utility (wc b c) gl dx dy (corner rx b) (corner ry c)) ≤ utility w g dx dy x y ∧
    utility w g dx dy x y ≤ max4 (fun b c=>utility (wu b c) gu dx dy (corner rx b) (corner ry c)) := by
  constructor
  · obtain ⟨b,eB⟩ := adverse_is_corner rx (total w dx)
    obtain ⟨c,eC⟩ := adverse_is_corner ry (total w dy)
    have a := ordered_fill_minimizes lo hi _ (wc b c) w (cut b c) (hc b c) hw (hs b c)
    change utility (wc b c) gl dx dy (corner rx b) (corner ry c) ≤
      utility w gl dx dy (corner rx b) (corner ry c) at a
    have aa : utility (wc b c) gl dx dy (corner rx b) (corner ry c) ≤ lower w gl dx dy rx ry := by
      rw [←lower_attained w gl dx dy rx ry,←eB,←eC]
      exact a
    exact (min4_le_case _ b c).trans
      (aa.trans (utility_lower w gl g dx dy rx ry x y
      (fun i=>le_trans (hlo i) (hw.1 i).1) (fun i=>(hG i).1) hx hy))
  · obtain ⟨b,eB⟩ := favorable_is_corner rx (total w dx)
    obtain ⟨c,eC⟩ := favorable_is_corner ry (total w dy)
    have a := ordered_fill_maximizes lo hi _ (wu b c) w (cu b c) (hu b c) hw (ht b c)
    change utility w gu dx dy (corner rx b) (corner ry c) ≤
      utility (wu b c) gu dx dy (corner rx b) (corner ry c) at a
    have aa : upper w gu dx dy rx ry ≤ utility (wu b c) gu dx dy (corner rx b) (corner ry c) := by
      rw [←upper_attained w gu dx dy rx ry,←eB,←eC]
      exact a
    exact (utility_upper w gu g dx dy rx ry x y
      (fun i=>le_trans (hlo i) (hw.1 i).1) (fun i=>(hG i).2) hx hy).trans
        (aa.trans (case_le_max4 (fun b c=>utility (wu b c) gu dx dy (corner rx b) (corner ry c)) b c))


theorem global_extreme_worlds (lo hi gl gu dx dy : I→ℝ) (rx ry : ℝ)
    (wc wu : Bool→Bool→I→ℝ) (hlu : ∀ i, gl i≤gu i) (hrx : 0≤rx) (hry : 0≤ry)
    (hc : ∀ b c, massBox lo hi (wc b c)) (hu : ∀ b c, massBox lo hi (wu b c)) :
    let feasible := fun (w g : I→ℝ) (x y : ℝ) =>
      massBox lo hi w ∧ (∀ i, gl i≤g i ∧ g i≤gu i) ∧
        (-rx≤x ∧ x≤rx) ∧ (-ry≤y ∧ y≤ry)
    (∃ w g x y, feasible w g x y ∧
      utility w g dx dy x y =
        min4 (fun b c=>utility (wc b c) gl dx dy (corner rx b) (corner ry c))) ∧
    (∃ w g x y, feasible w g x y ∧
      utility w g dx dy x y =
        max4 (fun b c=>utility (wu b c) gu dx dy (corner rx b) (corner ry c))) := by
  dsimp only
  constructor
  · obtain ⟨b,c,e⟩ := exact_corner_lower_attainment
      (fun b c=>utility (wc b c) gl dx dy (corner rx b) (corner ry c))
    exact ⟨wc b c, gl, corner rx b, corner ry c,
      ⟨hc b c, (fun i=>⟨le_rfl,hlu i⟩), corner_feasible rx b hrx, corner_feasible ry c hry⟩, e.symm⟩
  · obtain ⟨b,c,e⟩ := exact_corner_upper_attainment
      (fun b c=>utility (wu b c) gu dx dy (corner rx b) (corner ry c))
    exact ⟨wu b c, gu, corner rx b, corner ry c,
      ⟨hu b c, (fun i=>⟨hlu i,le_rfl⟩), corner_feasible rx b hrx, corner_feasible ry c hry⟩, e.symm⟩

#print axioms ordered_fill_minimizes
#print axioms ordered_fill_maximizes
#print axioms corner_feasible
#print axioms adverse_is_corner
#print axioms favorable_is_corner
#print axioms four_corner_necessary_sufficient
#print axioms min4_le_case
#print axioms case_le_max4
#print axioms exact_corner_lower_attainment
#print axioms exact_corner_upper_attainment
#print axioms global_envelope_given_fill
#print axioms global_extreme_worlds
end
end Q9PhysicalSwitch
