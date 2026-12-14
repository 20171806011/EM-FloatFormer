import Std

/- A matching-union obstruction to one old code for several queries.
   Exact rational parts of the proof; the analytic and coding steps are
   documented separately. No physical measurement is embedded. -/
namespace Joint
set_option maxHeartbeats 2400000

theorem square (x : Rat) : 0 ≤ x*x := by
  rcases (Rat.le_total (a:=0) (b:=x)) with h|h
  · exact Rat.mul_nonneg h h
  have h1 : 0 ≤ -x := by grind
  have h2 := Rat.mul_nonneg h1 h1
  grind

def signed (x y : Rat) := (2*x+y)*(2*x+y)+(2*x-y)*(2*x-y)

theorem blind (x y z : Rat) :
    4*signed x z + 4*signed y z =
    3*signed x y + 3*signed y x + signed z x + signed z y := by
  unfold signed; grind

theorem oneBlind (x y z : Rat) :
    (4*signed x z + 4*signed y z)/256 = (2*x*x+2*y*y+z*z)/16 := by
  unfold signed; grind

theorem transfer (s u v : Rat) (hs : 0 ≤ s) (ht : s ≤ 1) (hg : 2 ≤ u+v) :
    4*s*(1-s) ≤ s*u*u+(1-s)*v*v := by
  have h1 := Rat.mul_nonneg (by grind : 0 ≤ u+v-2) (by grind : 0 ≤ u+v+2)
  have h2 := Rat.mul_nonneg hs (by grind : 0 ≤ 1-s)
  have h3 := Rat.mul_nonneg h1 h2
  have h4 := square (s*u-(1-s)*v)
  grind

def separated (p q : Rat) :=
  (p < 1/4 ∧ 1/4 < q) ∨ (q < 1/4 ∧ 1/4 < p)

theorem threshold (a s : Rat) (ha : 7/16 ≤ a) (hb : a ≤ 9/16)
    (_hn : 1/12 ≤ s) (hf : s ≤ 2/5) : separated (a*s) (a*(1-s)) := by
  have h1 := Rat.mul_le_mul_of_nonneg_left hf (by grind : 0 ≤ a)
  have h2 := Rat.mul_le_mul_of_nonneg_left (by grind : 3/5 ≤ 1-s) (by grind : 0 ≤ a)
  exact Or.inl ⟨by grind,by grind⟩

theorem surplus (s a u v : Rat) (ha : 7/16 ≤ a) (hs : 1/12 ≤ s) (ht : s ≤ 11/12)
    (hu : 2 ≤ u) :
    1/120 < a*(s*u*u+(1-s)*v*v-4*s*(1-s)) := by
  have h1 := Rat.mul_nonneg (by grind : 0 ≤ u-2) (by grind : 0 ≤ u+2)
  have h2 := Rat.mul_nonneg (by grind : 0 ≤ s) h1
  have h3 := Rat.mul_nonneg (by grind : 0 ≤ 1-s) (square v)
  have h4 := Rat.mul_nonneg (by grind : 0 ≤ s-1/12) (by grind : 0 ≤ s+1/12)
  have h5 : 1/36 ≤ s*u*u+(1-s)*v*v-4*s*(1-s) := by grind
  have h6 := Rat.mul_le_mul_of_nonneg_left h5 (by grind : 0 ≤ a)
  grind

theorem wide (s a u v : Rat) (ha : 7/16 ≤ a) (hs : 1/12 ≤ s) (ht : s ≤ 11/12)
    (h : 4 ≤ u+v) :
    1/120 < a*(s*u*u+(1-s)*v*v-4*s*(1-s)) := by
  have h1 := transfer s (u/2) (v/2) (by grind) (by grind) (by grind)
  have h2 := Rat.mul_nonneg (by grind : 0 ≤ s-1/12) (by grind : 0 ≤ 11/12-s)
  have h3 : 11/12 ≤ s*u*u+(1-s)*v*v-4*s*(1-s) := by grind
  have h4 := Rat.mul_le_mul_of_nonneg_left h3 (by grind : 0 ≤ a)
  grind

theorem triangle (p q r : Rat) :
    ¬(separated p q ∧ separated q r ∧ separated r p) := by
  unfold separated; grind

theorem jointGap (x y z p q r : Rat) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ax : x < 1/120 → separated p q)
    (ay : y < 1/120 → separated q r)
    (az : z < 1/120 → separated r p) :
    1/480 ≤ (3*x+3*y+2*z)/8 := by
  have h := triangle p q r
  grind

theorem posteriorGap (x y z h : Rat)
    (hgap : 1/480 ≤ (3*x+3*y+2*z)/8 - h)
    (hh : 16/25 ≤ h) :
    1/7680 ≤ (3*x+3*y+2*z)/128 - 1/25 := by
  grind

theorem detect (dominant other : Rat)
    (hd : 1/2-1/8 < dominant ∧ dominant < 1/2+1/8)
    (ho : -1/4-1/8 < other ∧ other < 1/4+1/8) :
    other < dominant ∧ -other < dominant := by grind

def s (b : Bool) : Rat := if b then 1 else -1
def productBit (x y : Bool) := !(x ^^ y)

theorem commonSplit (x y : Bool) :
    s (productBit x y) = s x * s y ∧
    s y = s x * s (productBit x y) ∧ s x = s y * s (productBit x y) := by
  cases x <;> cases y <;> simp [productBit,s] <;> grind

theorem meanShrink (p : Rat) :
    (1-p)*(1-(1-2*p))*(1-(1-2*p)) + p*(-1-(1-2*p))*(-1-(1-2*p)) =
    4*p*(1-p) := by grind

end Joint
