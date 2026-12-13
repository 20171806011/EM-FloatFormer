import BreakEven
noncomputable section
namespace Gate
-- A supporting price for the exact free-key assignment problem.
-- h is heavy mass, z is light mass, and x is the interpolation knot.
structure Line (h z x B C : ℝ) : Prop where
  active : 0 < x
  slope : 1/h ≤ B
  intercept : 3/(2*h) ≤ C
  through : C=1/x+B*x
  previous : B*x*(x-z) ≤ 1
  next : 1 ≤ B*x*(x+z)

variable {h z x y B C : ℝ}

theorem moving_line (p : 0 < h) (q : 1/2 ≤ h) (a : 0 < z) (b : 0 < x)
    (d : x ≤ h) (e : x+z ≤ 1) :
    Line h z x (1/(x*(x+z))) (1/x+1/(x+z)) := by
  refine ⟨b,?_,?_,?_,?_,?_⟩
  · apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    exact (mul_le_of_le_one_right b.le e).trans d
  · have g := div_le_div_of_nonneg_left zero_le_one b d
    have t := div_le_div_of_nonneg_left zero_le_one (show 0 < x+z by positivity) e
    have v : 3/(2*h) ≤ 1/h+1 := by field_simp;linarith
    linarith
  · field_simp
  · field_simp;linarith
  field_simp;exact le_rfl

theorem flat_line (p : 0 < h) (a : 0 < z) (s : h+z=1) (b : 0 < x)
    (d : h ≤ x) (e : x ≤ 1) (f : 2*z ≤ x) :
    Line h z x (1/h) (1/x+x/h) := by
  refine ⟨b,le_rfl,?_,?_,?_,?_⟩
  · field_simp
    nlinarith [sq_nonneg (1-x)]
  · ring
  · field_simp
    exact (mul_le_of_le_one_left (by linarith : 0 ≤ x-z) e).trans (by linarith)
  field_simp
  nlinarith [mul_nonneg b.le (show 0 ≤ x+z-1 by linarith)]

theorem light_support (l : Line h z x B C) (p : 0 < h) (g : 0 < z) (v : 0 < y)
    (step : y ≤ x-z ∨ y=x ∨ x+z ≤ y) : C-B*y ≤ 1/y := by
  have t := l.active
  have u := (show 0 ≤ 1/h by positivity).trans l.slope
  rw [l.through]
  rcases step with a|a|a
  · have d := (mul_le_mul_of_nonneg_left a (mul_nonneg u t.le)).trans l.previous
    field_simp
    linarith only [mul_nonneg (show 0 ≤ x-y by linarith) (sub_nonneg.mpr d)]
  · rw [a];linarith
  have d := l.next.trans (mul_le_mul_of_nonneg_left a (mul_nonneg u t.le))
  field_simp
  linarith only [mul_nonneg (show 0 ≤ y-x by linarith) (sub_nonneg.mpr d)]

theorem add_large (p : 0 < h) (a : h ≤ x) (b : h ≤ y) (c : 3/(2*h) ≤ C) :
    1/x+(1/y-C) ≤ 1/(x+y) := by
  have e := p.trans_le a
  have f := p.trans_le b
  have d : 1/x+1/y-1/(x+y) ≤ 3/(2*h) := by
    field_simp
    obtain ⟨r,hr,er⟩ : ∃ r,0≤r ∧ x=h+r := ⟨x-h,by linarith,by ring⟩
    obtain ⟨s,hs,es⟩ : ∃ s,0≤s ∧ y=h+s := ⟨y-h,by linarith,by ring⟩
    rw [er,es]
    ring_nf
    nlinarith [mul_nonneg (sq_nonneg h) hr,mul_nonneg (sq_nonneg h) hs,
      mul_nonneg p.le (sq_nonneg r),mul_nonneg p.le (sq_nonneg s),
      mul_nonneg p.le (mul_nonneg hr hs),mul_nonneg (sq_nonneg r) hs,
      mul_nonneg (sq_nonneg s) hr]
  linarith

theorem add_small (p : 0 < h) (q : 0 < z) (s : h+z=1) (a : h ≤ x) (b : 1/h ≤ B) :
    1/x-B*z ≤ 1/(x+z) := by
  have d := p.trans_le a
  have t : h ≤ x*(x+z) :=
    a.trans (le_mul_of_one_le_right d.le (by linarith))
  have u : 1/(x*(x+z)) ≤ B :=
    (div_le_div_of_nonneg_left zero_le_one p t).trans b
  have eq : 1/x-1/(x+z)=(1/(x*(x+z)))*z := by field_simp;ring
  linarith only [eq,mul_le_mul_of_nonneg_right u q.le]

end Gate
end

#print axioms Gate.moving_line
#print axioms Gate.flat_line
#print axioms Gate.light_support
#print axioms Gate.add_large
#print axioms Gate.add_small
