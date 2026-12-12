import Support
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! Coupling across *two lists of fixed noises*, never across a noise
    selected in response to a private sensor.  u,v are the state masses
    on the early/late hypotheses, with prior weights w,1 already applied. -/
noncomputable section
namespace LagROC
open Finset

def matched (m u v cost : ℝ) :=
  m*min u v/4 ≤ cost ∧ ((4*u ≤ v ∨ 4*v ≤ u) → m*min u v ≤ cost)

theorem local_loss {u v a b : ℝ} (hx : 0 ≤ u) (hy : 0 ≤ v)
    (p : 0 ≤ a) (q : 0 ≤ b) (ratio : a ≤ 4*b ∧ b ≤ 4*a)
    {r : ℝ} (hr : prob r) :
    let L := u*a*r+v*b*(1-r)
    a*min u v/4 ≤ L ∧ (4*u ≤ v → a*min u v ≤ L) ∧
      (4*v ≤ u → b*min u v ≤ L) := by
  dsimp only
  have z := le_min hx hy
  have i := min_le_left u v
  have j := min_le_right u v
  have left := mul_le_mul_of_nonneg_left i p
  have right := mul_le_mul_of_nonneg_left j q
  have h := sub_nonneg.mpr hr.2
  refine ⟨?_,?_,?_⟩
  · have la : a*min u v/4 ≤ u*a := by linarith [mul_nonneg p z]
    have lb : a*min u v/4 ≤ v*b := by linarith [mul_le_mul_of_nonneg_right ratio.1 z]
    linarith [mul_le_mul_of_nonneg_right la hr.1, mul_le_mul_of_nonneg_right lb h]
  · intro cond
    have lb : a*min u v ≤ v*b := by
      linarith [mul_le_mul_of_nonneg_right ratio.1 hx, mul_le_mul_of_nonneg_right cond q]
    linarith [mul_le_mul_of_nonneg_right left hr.1, mul_le_mul_of_nonneg_right lb h]
  · intro cond
    have la : b*min u v ≤ u*a := by
      linarith [mul_le_mul_of_nonneg_right ratio.2 hy, mul_le_mul_of_nonneg_right cond p]
    linarith [mul_le_mul_of_nonneg_right right h, mul_le_mul_of_nonneg_right la hr.1]

theorem fixed_probe {I : Type} [Fintype I] (p q r : I → ℝ) {m u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hρ : ∀ i, p i ≤ 4*q i ∧ q i ≤ 4*p i) (hr : ∀ i, prob (r i))
    (a : ∑ i, p i = m) (b : ∑ i, q i = m) :
    matched m u v (∑ i, (u*p i*r i + v*q i*(1-r i))) := by
  have one i := local_loss hu hv (hp i) (hq i) (hρ i) (hr i)
  refine ⟨?_,?_⟩
  · have l := sum_le_sum (s:=univ) fun i _ => (one i).1
    simp only [div_eq_mul_inv, ← sum_mul, a] at l ⊢
    exact l
  · rintro (c|c)
    · have l := sum_le_sum (s:=univ) fun i _ => (one i).2.1 c
      rw [← sum_mul, a] at l
      exact l
    · have l := sum_le_sum (s:=univ) fun i _ => (one i).2.2 c
      rw [← sum_mul, b] at l
      exact l

theorem mixed_probe {m u v x y z r : ℝ} (hx : matched m u v x)
    (hy : matched m u v y) (p : prob r) (extra : (1-r)*x+r*y ≤ z) :
    matched m u v z := by
  refine ⟨?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hx.1 (sub_nonneg.mpr p.2),
      mul_le_mul_of_nonneg_left hy.1 p.1]
  · intro c
    linarith [mul_le_mul_of_nonneg_left (hx.2 c) (sub_nonneg.mpr p.2),
      mul_le_mul_of_nonneg_left (hy.2 c) p.1]

theorem balanced {u v u' v' w : ℝ} (h : u+u' = w) (g : v+v' = 1)
    (hu : 0 ≤ u) (hu' : 0 ≤ u') (hw : w ≤ 1/4) (ha : v ≤ 4*u) (hb : u ≤ 4*v) :
    w/4 ≤ min u v+min u' v' := by
  have l : u/4 ≤ min u v := le_min (by linarith) (by linarith)
  have r : u' ≤ v' := by linarith
  rw [min_eq_left r]
  linarith

theorem aggregate {m x y u u' v v' w R : ℝ}
    (h : u+u' = w) (g : v+v' = 1) (hu : 0 ≤ u) (hu' : 0 ≤ u')
    (hw : w ≤ 1/4) (hm : 0 ≤ m) (hx : matched m u v x) (hy : matched m u' v' y)
    (cost : R ≤ min u v+min u' v') : m*min R (w/16) ≤ x+y := by
  have rough : m*(min u v+min u' v')/4 ≤ x+y := by linarith [hx.1,hy.1]
  by_cases b : 4*u ≤ v ∨ 4*v ≤ u
  · by_cases c : 4*u' ≤ v' ∨ 4*v' ≤ u'
    · linarith [mul_le_mul_of_nonneg_left ((min_le_left _ (w/16)).trans cost) hm,
        hx.2 b,hy.2 c]
    · push Not at c
      have s := balanced (by linarith : u'+u=w) (by linarith : v'+v=1)
        hu' hu hw c.1.le c.2.le
      linarith [mul_le_mul_of_nonneg_left s hm, mul_le_mul_of_nonneg_left (min_le_right R (w/16)) hm]
  · push Not at b
    have s := balanced h g hu hu' hw b.1.le b.2.le
    linarith [mul_le_mul_of_nonneg_left s hm, mul_le_mul_of_nonneg_left (min_le_right R (w/16)) hm]

def bit (u v : ℝ) : ℝ := if u ≤ v then 1 else 0

theorem bit_valid (u v : ℝ) : prob (bit u v) := by
  unfold bit; split <;> norm_num [prob]

theorem optimal_bit (u v : ℝ) : u*bit u v + v*(1-bit u v) = min u v := by
  rcases le_total u v with h|h
  · simp [bit,h]
  · rw [min_eq_right h]
    unfold bit
    split <;> simp; linarith

def classify (w p s : ℝ) : Map where
  c := bit (w*(1-p)) (1-s)
  b := bit (w*p) s - bit (w*(1-p)) (1-s)
  good := by
    intro x hx
    let l := bit (w*(1-p)) (1-s)
    let r := bit (w*p) s
    change prob (l+(r-l)*x)
    have a : prob l := bit_valid _ _
    have b : prob r := bit_valid _ _
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) a.1, mul_nonneg hx.1 b.1]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr a.2),
        mul_nonneg hx.1 (sub_nonneg.mpr b.2)]

theorem bayes (w p s : ℝ) :
    1-F (classify w p s) s+w*F (classify w p s) p =
    min (w*p) s+min (w*(1-p)) (1-s) := by
  rw [← optimal_bit, ← optimal_bit]
  simp only [F, classify]
  ring

theorem row_and_probe (f g H : Map) {a k : ℕ} {x w R m c₁ c₀ : ℝ}
    (px : prob x) (ha : Even a) (hk : 1 ≤ k) (hw : prob w) (h4 : w ≤ 1/4)
    (hy : R ≤ w/2) (hm : 0 ≤ m)
    (test : ∀ z, prob z → R ≤ 1-z^k+w*z^(a+k))
    (pe : prob (early f g H a k x)) (pl : prob (late f g H a k x))
    (r₁ : matched m (w*early f g H a k x) (late f g H a k x) c₁)
    (r₀ : matched m (w*(1-early f g H a k x)) (1-late f g H a k x) c₀) :
    m*min R (w/16) ≤ c₁+c₀ := by
  let p := early f g H a k x
  let s := late f g H a k x
  apply aggregate (w:=w) (by ring) (by ring) (mul_nonneg hw.1 pe.1)
    (mul_nonneg hw.1 (sub_nonneg.mpr pe.2)) h4 hm r₁ r₀
  rw [← bayes]
  exact no_probe f g H (classify w p s) px ha hk hw hy
    ((classify w p s).good _ pl).2 test

#print axioms local_loss
#print axioms fixed_probe
#print axioms mixed_probe
#print axioms balanced
#print axioms aggregate
#print axioms bit_valid
#print axioms optimal_bit
#print axioms bayes
#print axioms row_and_probe

end LagROC
