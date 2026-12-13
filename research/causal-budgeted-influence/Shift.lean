import Parabola
noncomputable section
namespace Tilt

structure Clock (S L : ℝ) : Prop where
  big : 3 ≤ S
  pos : 0 < L
  ordered : L ≤ S
  diff : (S-L)*(S+L)=1

variable {S L w j u x y d : ℝ}

theorem waiter (a : 0 ≤ u) (c : Clock S L) (q : 0 ≤ w)
    (small : ((x-y)/2)^2 * ((S+L)*(w+S)) ≤ bend (avg x y)) :
    curve u w S (avg x y) ≤ avg (curve u w L x) (curve u w L y) := by
  have p := c.big
  have r := c.pos
  have e := mul_le_mul_of_nonneg_left small (sub_nonneg.mpr c.ordered)
  have f : ((x-y)/2)^2*(w+S) ≤ bend (avg x y)*(S-L) := by
    calc
      _ = (S-L)*(S+L)*(((x-y)/2)^2*(w+S)) := by rw [c.diff,one_mul]
      _ = (S-L)*(((x-y)/2)^2*((S+L)*(w+S))) := by ring
      _ ≤ _ := by rw [mul_comm (bend _)];exact e
  have l : 0 < w+L := by linarith
  have z : 0 < w+S := by linarith
  have eq : avg (curve u w L x) (curve u w L y) - curve u w S (avg x y) =
      u*w / ((w+L)*(w+S)) * (bend (avg x y)*(S-L)-((x-y)/2)^2*(w+S)) := by
    unfold curve bend avg frac
    field_simp
    ring
  exact sub_nonneg.mp (eq.symm ▸ mul_nonneg (div_nonneg (mul_nonneg a q)
    (mul_pos l z).le) (sub_nonneg.mpr f))

theorem time_cap (c : Clock S L) (l : j ≤ w) (z : j ≤ 2) :
    (S+L)*(w+S) ≤ 4*((w-j+S)^2-1) := by
  have d : 3 ≤ w-j+S := by linarith [c.big]
  have f : 0 ≤ S+L := by linarith [c.big,c.pos]
  have p : S+L ≤ 2*(w-j+S) := by linarith [c.ordered]
  have q : w+S ≤ (w-j+S)+2 := by linarith
  have e := mul_le_mul_of_nonneg_left q f
  have g := mul_le_mul_of_nonneg_right p (show 0 ≤ (w-j+S)+2 by linarith)
  nlinarith only [d,e,g,sq_nonneg (w-j+S-3)]

theorem charge (a : 0 ≤ u) (c : Clock S L) (p : 0 ≤ j) (l : j ≤ w)
    (h : onUnit x) (g : bend x ≤ d * (w-j+S)) :
    curve u w S x - j * room u w S d ≤ curve u (w-j) L x := by
  refine le_trans ?_ (curve_time a (sub_nonneg.mpr l) c.pos c.ordered h)
  have z : 0 < w+S := by linarith [c.big]
  have r : 0 < w-j+S := by linarith [c.big]
  have eq : curve u (w-j) S x - (curve u w S x - j*room u w S d) =
      (u*j*S)/((w+S)*(w-j+S)) * (d*(w-j+S)-bend x) := by
    unfold curve room frac
    field_simp
    ring
  apply sub_nonneg.mp
  rw [eq]
  exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg a p) (by linarith [c.big]))
    (mul_pos z r).le) (sub_nonneg.mpr g)

theorem charged_pair (a : 0 ≤ u) (c : Clock S L) (p : 0 ≤ j) (l : j ≤ w)
    (z : j ≤ 2) (h : onUnit x) (g : onUnit y) (e : y ≤ x)
    (large : bend (avg x y) ≤ ((x-y)/2)^2 * ((S+L)*(w+S))) :
    curve u w S x - j * room u w S ((x-y)/2) ≤ curve u (w-j) L x ∧
    curve u w S y - j * room u w S ((x-y)/2) ≤ curve u (w-j) L y := by
  obtain ⟨t,r⟩ := both_cost (by linarith [c.big]) h g e large (time_cap c l z)
  exact ⟨charge a c p l h t,charge a c p l g r⟩

end Tilt
end

#print axioms Tilt.waiter
#print axioms Tilt.time_cap
#print axioms Tilt.charge
#print axioms Tilt.charged_pair
