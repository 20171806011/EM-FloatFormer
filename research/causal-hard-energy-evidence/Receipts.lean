import Lab
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Hard

def h : ℝ := 1/16
def w : ℝ := 3/8
def cut : ℝ := 57/512
def star : ℝ := 3/32

/-- Unnormalized terminal risk with abstention 1/3. -/
def leaf (u v : ℝ) := min (min u v) ((u+v)/3)

theorem use_left (u v : ℝ) : leaf u v ≤ u :=
  (min_le_left _ _).trans (min_le_left _ _)
theorem use_right (u v : ℝ) : leaf u v ≤ v :=
  (min_le_left _ _).trans (min_le_right _ _)

def two (x y : ℝ) :=
  leaf ((1-x)*(1-y)) (x*y) + leaf ((1-x)*y) (x*(1-y))

def three (x y z : ℝ) :=
  leaf ((1-x)*(1-y)*(1-z)) (x*y*z)
  + leaf ((1-x)*(1-y)*z) (x*y*(1-z))
  + leaf ((1-x)*y*(1-z)) (x*(1-y)*z)
  + leaf ((1-x)*y*z) (x*(1-y)*(1-z))

/-- SS and L suffixes after a sign with conditional error x. -/
def ss (x : ℝ) := (4*three x h h + 4*three x h w + three x w w)/9
def follow (x q : ℝ) := (2*two x h + two x q)/3

theorem short_rows :
    ss h = 143/4608 ∧ ss w = 121/1536 ∧ ss star = 271/6912 := by
  norm_num [ss,three,leaf,h,w,star]

theorem two_swap (x y : ℝ) : two x y = two y x := by
  unfold two
  rw [mul_comm (1-y) (1-x),mul_comm y x,mul_comm (1-y) x,mul_comm y (1-x)]
  unfold leaf
  rw [min_comm (x*(1-y)) ((1-x)*y),add_comm (x*(1-y)) ((1-x)*y)]

theorem agree {x y : ℝ} (_hx : 0 ≤ x) (ux : x ≤ w) (hy : 0 ≤ y) (uy : y ≤ w) :
    leaf ((1-x)*(1-y)) (x*y) = x*y := by
  unfold w at ux uy
  have bound := mul_nonneg (sub_nonneg.mpr ux) hy
  unfold leaf
  rw [min_eq_right (by nlinarith : x*y ≤ (1-x)*(1-y))]
  apply min_eq_left
  nlinarith

theorem two_lower {x y : ℝ} (hx : 0 ≤ x) (xy : x ≤ y) (uy : y ≤ w) :
    x*(x+2)/3 ≤ two x y := by
  unfold two
  rw [agree hx (xy.trans uy) (hx.trans xy) uy]
  rw [← sub_le_iff_le_add']
  unfold leaf
  have aux := mul_nonneg hx (sub_nonneg.mpr xy)
  have aux' := mul_nonneg (sub_nonneg.mpr xy) (by unfold w at uy; linarith : 0 ≤ 1-x)
  have aux'' := mul_nonneg hx (by unfold w at uy; linarith : 0 ≤ 1-x)
  apply le_min
  · apply le_min <;> nlinarith
  nlinarith

theorem two_close {x y : ℝ} (lx : h ≤ x) (ux : x ≤ cut) (ly : h ≤ y) (uy : y ≤ cut) :
    two x y = (x+y+x*y)/3 := by
  unfold h at lx ly
  unfold cut at ux uy
  have h₁ := mul_nonneg (by linarith : 0 ≤ (2:ℝ)/17-x) (by linarith : 0 ≤ 1+y)
  have h₂ := mul_nonneg (by linarith : 0 ≤ (2:ℝ)/17-y) (by linarith : 0 ≤ 1+x)
  unfold two
  rw [agree (x:=x) (y:=y) (by linarith) (by unfold w; linarith)
    (by linarith) (by unfold w; linarith)]
  unfold leaf
  rw [min_eq_right (show ((1-x)*y+x*(1-y))/3 ≤ min ((1-x)*y) (x*(1-y)) from
    le_min (by nlinarith) (by nlinarith))]
  ring

theorem two_weak {q : ℝ} (l : h ≤ q) (u : q ≤ cut) : two w q = q := by
  unfold h at l
  unfold cut at u
  unfold two
  rw [agree (x:=w) (y:=q) (by norm_num [w]) le_rfl (by linarith) (by unfold w; linarith)]
  unfold w leaf
  rw [min_eq_left (by linarith : (1-(3:ℝ)/8)*q ≤ 3/8*(1-q))]
  rw [min_eq_left (by linarith : (1-(3:ℝ)/8)*q ≤ ((1-3/8)*q + 3/8*(1-q))/3)]
  ring

theorem two_weak_bound {q : ℝ} (l : cut ≤ q) (u : q ≤ w) : cut ≤ two w q := by
  unfold w at u
  unfold cut at l
  unfold two
  rw [agree (x:=w) (y:=q) (by norm_num [w]) le_rfl (by linarith) (by unfold w; linarith)]
  rw [← sub_le_iff_le_add']
  unfold leaf w cut
  apply le_min
  · apply le_min <;> linarith
  linarith

/-- With two strong signs, use majority of three. -/
theorem maj (x y : ℝ) : three x y y ≤ y*y + 2*y*(1-y)*x := by
  unfold three
  have z := add_le_add (add_le_add (add_le_add
    (use_right ((1-x)*(1-y)*(1-y)) (x*y*y))
    (use_right ((1-x)*(1-y)*y) (x*y*(1-y))))
    (use_right ((1-x)*y*(1-y)) (x*(1-y)*y)))
    (use_left ((1-x)*y*y) (x*(1-y)*(1-y)))
  linarith

theorem middle (x y z : ℝ) : three x y z ≤ y := by
  unfold three
  have r := add_le_add (add_le_add (add_le_add
    (use_right ((1-x)*(1-y)*(1-z)) (x*y*z))
    (use_right ((1-x)*(1-y)*z) (x*y*(1-z))))
    (use_left ((1-x)*y*(1-z)) (x*(1-y)*z)))
    (use_left ((1-x)*y*z) (x*(1-y)*(1-z)))
  linarith

theorem first (x y z : ℝ) : three x y z ≤ x := by
  unfold three
  have r := add_le_add (add_le_add (add_le_add
    (use_right ((1-x)*(1-y)*(1-z)) (x*y*z))
    (use_right ((1-x)*(1-y)*z) (x*y*(1-z))))
    (use_right ((1-x)*y*(1-z)) (x*(1-y)*z)))
    (use_right ((1-x)*y*z) (x*(1-y)*(1-z)))
  linarith

theorem ss_bound (x : ℝ) : ss x ≤ 17/576 + 47*x/288 := by
  unfold ss h
  linarith [maj x (1/16),middle x (1/16) w,first x w w]

/-- A useful bound at any posterior reachable after a long first read. -/
theorem after_long {x q : ℝ} (l : h ≤ x) (u : x ≤ q) (r : q ≤ w) :
    ss x + 13/4608 ≤ follow x q := by
  have a := two_lower (by norm_num [h] : 0 ≤ h) l (u.trans r)
  have b := two_lower (by linarith [show 0 ≤ h by norm_num [h]] : 0 ≤ x) u r
  rw [two_swap h x] at a
  unfold follow
  have s := ss_bound x
  unfold h at a l ⊢
  nlinarith [sq_nonneg x]

end Hard
#print axioms Hard.use_left
#print axioms Hard.use_right
#print axioms Hard.short_rows
#print axioms Hard.two_swap
#print axioms Hard.agree
#print axioms Hard.two_lower
#print axioms Hard.two_close
#print axioms Hard.two_weak
#print axioms Hard.two_weak_bound
#print axioms Hard.maj
#print axioms Hard.middle
#print axioms Hard.first
#print axioms Hard.ss_bound
#print axioms Hard.after_long
