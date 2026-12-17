import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Algebra of a repeated public tag. No final incomplete block is
    implicitly filled. H is the common string of intervening zero rows. -/
noncomputable section
namespace LagROC

def prob (z : ℝ) := 0 ≤ z ∧ z ≤ 1
structure Map where
  c : ℝ
  b : ℝ
  good : ∀ x, prob x → prob (c+b*x)
def F (a : Map) (x : ℝ) := a.c + a.b*x
def comp (g f : Map) : Map where
  c := g.c + g.b*f.c
  b := g.b*f.b
  good x hx := by
    rw [show g.c + g.b*f.c + g.b*f.b*x = g.c+g.b*(f.c+f.b*x) by ring]
    exact g.good _ (f.good _ hx)

theorem composed (g f : Map) (x : ℝ) : F (comp g f) x = F g (F f x) := by
  unfold F comp; dsimp; ring

theorem interval (f : Map) : prob f.c ∧ prob (f.c+f.b) := by
  simpa using And.intro (f.good 0 (by unfold prob; norm_num))
    (f.good 1 (by unfold prob; norm_num))

theorem bounded (f : Map) : -1 ≤ f.b ∧ f.b ≤ 1 := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := interval f
  constructor <;> linarith

theorem fixed (f : Map) : ∃ x, prob x ∧ F f x = x := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := interval f
  rcases (bounded f).2.eq_or_lt with e|lt
  · exact ⟨0,by unfold prob; norm_num,by unfold F; linarith⟩
  have pos : 0 < 1-f.b := by linarith
  refine ⟨f.c/(1-f.b), ⟨div_nonneg a pos.le, (div_le_one pos).mpr (by linarith)⟩, ?_⟩
  unfold F
  field_simp
  ring

theorem mix (g : Map) (x y b : ℝ) :
    F g ((1-b)*x+b*y) = (1-b)*F g x + b*F g y := by unfold F; ring

def powRow (g : Map) : ℕ → ℝ → ℝ
  | 0, x => x
  | n+1, x => F g (powRow g n x)

theorem powered (g : Map) {q : ℝ} (hq : F g q = q) (n : ℕ) (x : ℝ) :
    powRow g n x = (1-g.b^n)*q + g.b^n*x := by
  induction n with
  | zero => simp [powRow]
  | succ n ih =>
    rw [powRow, ih, mix, hq, pow_succ]
    have id : F g x = q+g.b*(x-q) := by unfold F at *; linarith
    rw [id]; ring

def early (f g H : Map) (a k : ℕ) (x : ℝ) :=
  powRow (comp f H) (a+k) (F g x)
def late (f g H : Map) (a k : ℕ) (x : ℝ) :=
  powRow (comp f H) k (F g (powRow (comp H f) a x))

/-- At pre-tag cuts use Hf; at post-tag cuts use fH. Their fixed points
    are q and f(q) respectively. An arbitrary common final action is h. -/
theorem reduce (f g H h : Map) (a k : ℕ) {x q : ℝ}
    (hq : F (comp H f) q = q) :
    let b := (comp f H).b
    let l := F h (F f q)
    let r := F h (F g q)
    let t := F h (F g x)
    F h (early f g H a k x) = (1-b^(a+k))*l + b^(a+k)*t ∧
    F h (late f g H a k x) =
      (1-b^k)*l + (b^k-b^(a+k))*r + b^(a+k)*t := by
  have hp : F (comp f H) (F f q) = F f q := by rw [composed, ← composed H f, hq]
  have hb : (comp H f).b = (comp f H).b := mul_comm _ _
  unfold early late
  rw [powered _ hp, powered _ hp, powered _ hq, hb, mix, mix, mix, mix]
  dsimp only
  rw [pow_add]
  constructor <;> ring

/-- This version makes the sign of the fixed-point coefficient explicit:
    for 0 ≤ w ≤ 1, minimize (w(1-v)-(1-y))*l by choosing an endpoint. -/
theorem envelope {l r t y v w : ℝ} (hl : prob l) (hr : prob r) (ht : prob t)
    (hv : 0 ≤ v) (hvy : v ≤ y) (hw : prob w) :
    let p := (1-v)*l+v*t
    let s := (1-y)*l+(y-v)*r+v*t
    min (1-y+w*v) w ≤ 1-s+w*p := by
  dsimp only
  have h1 := mul_nonneg (sub_nonneg.mpr hvy) (sub_nonneg.mpr hr.2)
  have h2 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hw.2) hv) (sub_nonneg.mpr ht.2)
  rcases le_total (1-y+w*v) w with h|h
  · rw [min_eq_left h]
    linarith [mul_nonneg (sub_nonneg.mpr h) hl.1]
  · rw [min_eq_right h]
    linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hl.2)]

theorem neg_center (G : Map) {c u : ℝ} (hc : F G c = c)
    (pc : prob c) (pu : prob u) (sgn : G.b < 0) :
    |G.b| * |c-u| ≤ 1/2 := by
  unfold F at hc
  have z := (interval G)
  have s := (bounded G).1
  have a : 2*(-G.b)*c ≤ 1 := by nlinarith [z.1.2, pc.1, mul_nonneg pc.1 (show 0 ≤ G.b+1 by linarith)]
  have b : 2*(-G.b)*(1-c) ≤ 1 := by
    nlinarith [z.2.1, mul_nonneg (sub_nonneg.mpr pc.2) (show 0 ≤ G.b+1 by linarith)]
  rw [abs_of_neg sgn, ← abs_of_pos (neg_pos.mpr sgn), ← abs_mul]
  exact abs_le.mpr ⟨by nlinarith [mul_nonneg (neg_nonneg.mpr sgn.le) (sub_nonneg.mpr pu.2)],
    by nlinarith [mul_nonneg (neg_nonneg.mpr sgn.le) pu.1]⟩

theorem contraction (h : Map) (x y : ℝ) : |F h x - F h y| ≤ |x-y| := by
  rw [show F h x-F h y = h.b*(x-y) by unfold F; ring, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr (bounded h))

theorem small_gap {l r t y v p s w : ℝ}
    (ep : p = (1-v)*l+v*t) (es : s = (1-y)*l+(y-v)*r+v*t)
    (gap : |y-v| * |r-l| ≤ 1/2) (h : s ≤ 1) (hw : prob w) :
    w/2 ≤ 1-s+w*p := by
  have e : s-p = (y-v)*(r-l) := by rw [ep,es]; ring
  rw [← abs_mul, ← e] at gap
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp gap).2 hw.1,
    mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr h)]

theorem even_gap {a k : ℕ} {b : ℝ} (ha : Even a) (hk : 1 ≤ k) (hb : |b| ≤ 1) :
    |b^k-b^(a+k)| ≤ |b| := by
  have h : 0 ≤ b^a := ha.pow_nonneg _
  have j : b^a ≤ 1 := (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hb)
  rw [show b^k-b^(a+k) = b^k*(1-b^a) by rw [pow_add]; ring, abs_mul, abs_pow,
    abs_of_nonneg (sub_nonneg.mpr j)]
  exact (mul_le_of_le_one_right (pow_nonneg (abs_nonneg b) _) (by linarith)).trans
    (by simpa using pow_le_pow_of_le_one (abs_nonneg b) hb hk)

theorem negative (f g H h : Map) {a k : ℕ} {x q w : ℝ}
    (hq : F (comp H f) q = q) (pq : prob q)
    (ha : Even a) (hk : 1 ≤ k) (sgn : (comp f H).b < 0)
    (hs : F h (late f g H a k x) ≤ 1) (hw : prob w) :
    w/2 ≤ 1-F h (late f g H a k x)+w*F h (early f g H a k x) := by
  have hp : F (comp f H) (F f q) = F f q := by rw [composed, ← composed H f, hq]
  have b := (reduce f g H h a k (x:=x) hq)
  apply small_gap b.1 b.2 _ hs hw
  have upper := even_gap ha hk (abs_le.mpr (bounded (comp f H)))
  rw [abs_sub_comm (F h _)]
  exact (mul_le_mul upper (contraction h _ _) (abs_nonneg _) (abs_nonneg _)).trans
    (neg_center _ hp (f.good q pq) (g.good q pq) sgn)

#print axioms composed
#print axioms interval
#print axioms bounded
#print axioms fixed
#print axioms mix
#print axioms powered
#print axioms reduce
#print axioms envelope

#print axioms neg_center
#print axioms contraction
#print axioms small_gap
#print axioms even_gap
#print axioms negative

end LagROC
