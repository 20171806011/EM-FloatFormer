import Std

/-! Integer certificate for decoding the two visible coordinates of the
three-digit constellation.  A unit of integer separation is one unit in
the unscaled shear projection, whose common denominator is two. -/

namespace M3TripleDigits

/-- A multiple of a positive modulus in its open symmetric unit cell vanishes. -/
theorem small_multiple (M A B : Int) (hM : 0 < M)
    (lo : -M < B) (hi : B < M) (h : M*A + B = 0) : A = 0 ∧ B = 0 := by
  have ha : A = 0 := by
    by_cases hn : A < 0
    · have h1 : A ≤ -1 := by omega
      have hp := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hM)
      simp at hp
      omega
    · by_cases hp1 : 1 ≤ A
      · have hp := Int.mul_le_mul_of_nonneg_left hp1 (Int.le_of_lt hM)
        simp at hp
        omega
      · omega
  subst A
  simp_all

def digitBound (x K : Int) : Prop := -K < x ∧ x < K

/-- Twice the shear numerator at action zero. -/
def left (M x y : Int) : Int := (M+1)*x + 2*(M+2)*y
/-- Twice the shear numerator at action one half. -/
def middle (M x y : Int) : Int := -M*x + (M+2)*y
/-- Twice the shear numerator at action one. -/
def right (M x y : Int) : Int := -2*M*x - (M+1)*y

theorem left_zero (M K x y : Int) (hk : 0 < K) (hm : 8*K ≤ M)
    (hx : digitBound x K) (hy : digitBound y K) (hz : left M x y = 0) :
    x = 0 ∧ y = 0 := by
  obtain ⟨xl,xh⟩ := hx
  obtain ⟨yl,yh⟩ := hy
  have h : M*(x + 2*y) + (x+4*y) = 0 := by
    unfold left at hz
    grind
  have ⟨h1,h2⟩ := small_multiple M (x+2*y) (x+4*y) (by omega) (by omega) (by omega) h
  omega

theorem middle_zero (M K x y : Int) (hk : 0 < K) (hm : 8*K ≤ M)
    (hx : digitBound x K) (hy : digitBound y K) (hz : middle M x y = 0) :
    x = 0 ∧ y = 0 := by
  obtain ⟨xl,xh⟩ := hx
  obtain ⟨yl,yh⟩ := hy
  have h : M*(-x+y) + 2*y = 0 := by
    unfold middle at hz
    grind
  have ⟨h1,h2⟩ := small_multiple M (-x+y) (2*y) (by omega) (by omega) (by omega) h
  omega

theorem right_zero (M K x y : Int) (hk : 0 < K) (hm : 8*K ≤ M)
    (hx : digitBound x K) (hy : digitBound y K) (hz : right M x y = 0) :
    x = 0 ∧ y = 0 := by
  obtain ⟨xl,xh⟩ := hx
  obtain ⟨yl,yh⟩ := hy
  have h : M*(-2*x-y) - y = 0 := by
    unfold right at hz
    grind
  have hh : M*(-2*x-y) + (-y) = 0 := by omega
  have ⟨h1,h2⟩ := small_multiple M (-2*x-y) (-y) (by omega) (by omega) (by omega) hh
  omega

/-- In every one of the three projected integer grids, changing a visible
digit separates the sensor numerators by at least one in absolute value. -/
theorem unit_gap (M K x y : Int) (hk : 0 < K) (hm : 8*K ≤ M)
    (hx : digitBound x K) (hy : digitBound y K) (hd : x ≠ 0 ∨ y ≠ 0)
    (n : Int) (hn : n = left M x y ∨ n = middle M x y ∨ n = right M x y) :
    n ≤ -1 ∨ 1 ≤ n := by
  have h : n ≠ 0 := by
    intro hz
    rcases hn with hl | hc | hr
    · obtain ⟨h1,h2⟩ := left_zero M K x y hk hm hx hy (hl.symm.trans hz)
      omega
    · obtain ⟨h1,h2⟩ := middle_zero M K x y hk hm hx hy (hc.symm.trans hz)
      omega
    · obtain ⟨h1,h2⟩ := right_zero M K x y hk hm hx hy (hr.symm.trans hz)
      omega
  omega

#print axioms small_multiple
#print axioms left_zero
#print axioms middle_zero
#print axioms right_zero
#print axioms unit_gap

end M3TripleDigits
