import Projection

namespace Q9PhysicalSwitch
open Finset
noncomputable section

def adverse (r a : ℝ) : ℝ := if 0≤a then -r else r

theorem adverse_feasible (r a : ℝ) (hr : 0≤r) :
    -r≤adverse r a ∧ adverse r a≤r := by
  unfold adverse
  split <;> constructor <;> linarith

theorem adverse_product (r a : ℝ) :
    a*adverse r a = -(r*|a|) := by
  unfold adverse
  split
  · rw [abs_of_nonneg (by assumption)]
    ring
  · rw [abs_of_neg (lt_of_not_ge (by assumption))]
    ring

theorem all_products_above_adverse (r a t : ℝ) (ht : -r≤t) (ht' : t≤r) :
    -(r*|a|) ≤ a*t := by
  by_cases ha : 0≤a
  · rw [abs_of_nonneg ha]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr ht)]
  · have h : a<0 := lt_of_not_ge ha
    rw [abs_of_neg h]
    nlinarith [mul_nonneg (show 0≤-a by linarith) (sub_nonneg.mpr ht')]

theorem all_products_below_favorable (r a t : ℝ) (ht : -r≤t) (ht' : t≤r) :
    a*t ≤ r*|a| := by
  have H := all_products_above_adverse r a (-t) (by linarith) (by linarith)
  linarith

def total {I : Type*} [Fintype I] (w : I→ℝ) (g : I→ℝ) : ℝ :=
  ∑ i, w i*g i

def utility {I : Type*} [Fintype I] (w g dx dy : I→ℝ) (x y : ℝ) : ℝ :=
  total w (fun i => g i + dx i*x + dy i*y)

theorem utility_separates {I : Type*} [Fintype I] (w g dx dy : I→ℝ) (x y : ℝ) :
    utility w g dx dy x y = total w g + (total w dx)*x + (total w dy)*y := by
  unfold utility total
  simp_rw [mul_add,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]

def lower {I : Type*} [Fintype I] (w gl dx dy : I→ℝ) (rx ry : ℝ) : ℝ :=
  total w gl - rx*|total w dx| - ry*|total w dy|

def upper {I : Type*} [Fintype I] (w gu dx dy : I→ℝ) (rx ry : ℝ) : ℝ :=
  total w gu + rx*|total w dx| + ry*|total w dy|

theorem utility_lower {I : Type*} [Fintype I] (w gl g dx dy : I→ℝ) (rx ry x y : ℝ)
    (hw : ∀ i, 0≤w i) (hg : ∀ i, gl i≤g i)
    (hx : -rx≤x ∧ x≤rx) (hy : -ry≤y ∧ y≤ry) :
    lower w gl dx dy rx ry ≤ utility w g dx dy x y := by
  have T : total w gl ≤ total w g := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hg i) (hw i))
  have X := all_products_above_adverse rx (total w dx) x hx.1 hx.2
  have Y := all_products_above_adverse ry (total w dy) y hy.1 hy.2
  rw [utility_separates]
  unfold lower
  linarith

theorem utility_upper {I : Type*} [Fintype I] (w gu g dx dy : I→ℝ) (rx ry x y : ℝ)
    (hw : ∀ i, 0≤w i) (hg : ∀ i, g i≤gu i)
    (hx : -rx≤x ∧ x≤rx) (hy : -ry≤y ∧ y≤ry) :
    utility w g dx dy x y ≤ upper w gu dx dy rx ry := by
  have T : total w g ≤ total w gu := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hg i) (hw i))
  have X := all_products_below_favorable rx (total w dx) x hx.1 hx.2
  have Y := all_products_below_favorable ry (total w dy) y hy.1 hy.2
  rw [utility_separates]
  unfold upper
  linarith

theorem lower_attained {I : Type*} [Fintype I] (w gl dx dy : I→ℝ) (rx ry : ℝ) :
    utility w gl dx dy (adverse rx (total w dx)) (adverse ry (total w dy)) =
      lower w gl dx dy rx ry := by
  rw [utility_separates,adverse_product,adverse_product]
  unfold lower
  ring

theorem upper_attained {I : Type*} [Fintype I] (w gu dx dy : I→ℝ) (rx ry : ℝ) :
    utility w gu dx dy (-(adverse rx (total w dx))) (-(adverse ry (total w dy))) =
      upper w gu dx dy rx ry := by
  rw [utility_separates,mul_neg,mul_neg,adverse_product,adverse_product]
  unfold upper
  ring

theorem exact_fixed_share_strict_switch {I : Type*} [Fintype I]
    (w gl gu dx dy : I→ℝ) (rx ry : ℝ) (hw : ∀ i, 0≤w i) (hlu : ∀ i, gl i≤gu i)
    (hrx : 0≤rx) (hry : 0≤ry) :
    (∀ (g : I→ℝ) x y, (∀ i, gl i≤g i ∧ g i≤gu i) →
      (-rx≤x ∧ x≤rx) → (-ry≤y ∧ y≤ry) → 0<utility w g dx dy x y) ↔
      0<lower w gl dx dy rx ry := by
  constructor
  · intro H
    rw [←lower_attained]
    exact H gl _ _ (fun i => ⟨le_rfl,hlu i⟩) (adverse_feasible _ _ hrx) (adverse_feasible _ _ hry)
  · intro H g x y hg hx hy
    exact lt_of_lt_of_le H (utility_lower _ _ _ _ _ _ _ _ _ hw (fun i => (hg i).1) hx hy)

theorem no_reference_needed_for_cancelled_axis {I : Type*} [Fintype I]
    (w g dx dy : I→ℝ) (x y y' : ℝ) (h : total w dy=0) :
    utility w g dx dy x y = utility w g dx dy x y' := by
  simp only [utility_separates,h,zero_mul,add_zero]

#print axioms adverse_feasible
#print axioms adverse_product
#print axioms all_products_above_adverse
#print axioms all_products_below_favorable
#print axioms utility_separates
#print axioms utility_lower
#print axioms utility_upper
#print axioms lower_attained
#print axioms upper_attained
#print axioms exact_fixed_share_strict_switch
#print axioms no_reference_needed_for_cancelled_axis
end
end Q9PhysicalSwitch
