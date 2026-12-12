import Potential
noncomputable section
namespace Tilt

def bend (x : ℝ) := x * (1-x)
def frac (w S : ℝ) := w/(w+S)
def curve (u w S x : ℝ) := x + u * frac w S * bend x
def room (u w S d : ℝ) := u*d*(1-frac w S)

variable {u w S L x y m d k b c : ℝ}

theorem bend_nn (h : onUnit x) : 0 ≤ bend x :=
  mul_nonneg h.1 (sub_nonneg.mpr h.2)

theorem bend_close (h : onUnit x) (g : onUnit y) (h₁ : x-y ≤ d) (h₂ : y-x ≤ d) :
    bend x - d ≤ bend y := by
  have p := h.1
  have q := h.2
  have r := g.1
  have s := g.2
  unfold bend
  rcases le_total x y with eq|eq <;> nlinarith

theorem frac_unit (p : 0 ≤ w) (q : 0 < S) : onUnit (frac w S) :=
  ⟨div_nonneg p (by linarith), (div_le_iff₀ (by linarith : 0 < w+S)).2 (by linarith)⟩

theorem mid_unit (a : onUnit x) (b : onUnit y) : onUnit (avg x y) := by
  unfold onUnit avg at *
  constructor <;> linarith

theorem room_bound (a : 0 ≤ u) (z : u ≤ 1) (p : 0 ≤ w) (q : 0 < S)
    (h : onUnit x) (g : onUnit y) (e : y ≤ x) :
    curve u w S (avg x y)+room u w S ((x-y)/2) ≤
      aim ((1+u)/2) (curve u w S x) (curve u w S y) := by
  have m := mid_unit h g
  have l := bend_close (d:=(x-y)/2) m h (by unfold avg;linarith) (by unfold avg;linarith)
  have r := bend_close (d:=(x-y)/2) m g (by unfold avg;linarith) (by unfold avg;linarith)
  have t := aim_mono (p:=(1+u)/2) (by linarith) (by linarith) l r
  rw [aim_id] at t
  have v := mul_le_mul_of_nonneg_left t (mul_nonneg a (frac_unit p q).1)
  unfold curve room
  unfold aim avg at *
  linarith only [v]

theorem curve_stable (a : 0 ≤ u) (b : u ≤ 1) (p : 0 ≤ w) (q : 0 < S) :
    Stable u (curve u w S) := by
  refine ⟨by simp [curve,bend],by simp [curve,bend],?_⟩
  intro x y h g e
  have r : 0 ≤ room u w S ((x-y)/2) :=
    mul_nonneg (mul_nonneg a (by linarith)) (sub_nonneg.mpr (frac_unit p q).2)
  exact (le_add_of_nonneg_right r).trans (room_bound a b p q h g e)

theorem curve_time (a : 0 ≤ u) (p : 0 ≤ w) (q : 0 < L) (e : L ≤ S) (h : onUnit x) :
    curve u w S x ≤ curve u w L x := by
  have g : frac w S ≤ frac w L :=
    div_le_div_of_nonneg_left p (by linarith) (by linarith)
  exact add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g a)
    (bend_nn h)) x

-- At the switching boundary, c is the time factor (S+L)(w+S),
-- k = w + S - j is the denominator after spending j units.
theorem side_cost (p : 1 ≤ k) (q : b ≤ 1) (e : 4*m=1-b^2)
    (h₁ : 0 ≤ m) (h₂ : 0 ≤ d) (split : m ≤ d^2*c) (cap : c ≤ 4*(k^2-1)) :
    m + d*b ≤ d*k := by
  have m₁ := mul_le_mul_of_nonneg_left split h₁
  have m₂ := mul_le_mul_of_nonneg_left cap (mul_nonneg h₁ (sq_nonneg d))
  have t : 4*m*(k^2-1) ≤ (k-b)^2 := by
    rw [e]
    nlinarith only [sq_nonneg (1-k*b)]
  have m₃ := mul_le_mul_of_nonneg_left t (sq_nonneg d)
  have l : m^2 ≤ (d*(k-b))^2 := by linarith only [m₁,m₂,m₃]
  have r := mul_nonneg h₂ (show 0 ≤ k-b by linarith)
  have : m ≤ d*(k-b) := by nlinarith only [l,r]
  linarith only [this]

theorem both_cost (p : 1 ≤ k) (h : onUnit x) (g : onUnit y) (e : y ≤ x)
    (split : bend (avg x y) ≤ ((x-y)/2)^2*c) (cap : c ≤ 4*(k^2-1)) :
    bend x ≤ (x-y)/2*k ∧ bend y ≤ (x-y)/2*k := by
  have z := mid_unit h g
  have s := bend_nn z
  have d : 0 ≤ (x-y)/2 := by linarith
  have f := side_cost (b:=1-2*avg x y) p (by linarith [z.1]) (by unfold bend;ring)
    s d split cap
  have l := side_cost (b:=2*avg x y-1) p (by linarith [z.2]) (by unfold bend;ring)
    s d split cap
  unfold bend avg at *
  constructor <;> nlinarith only [f,l,sq_nonneg (x-y)]

end Tilt
end

#print axioms Tilt.bend_nn
#print axioms Tilt.bend_close
#print axioms Tilt.frac_unit
#print axioms Tilt.mid_unit
#print axioms Tilt.room_bound
#print axioms Tilt.curve_stable
#print axioms Tilt.curve_time
#print axioms Tilt.side_cost
#print axioms Tilt.both_cost
