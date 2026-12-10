import Std

/-! Core lemmas at arbitrary common integer scale e (=local error) and B.
No finite enumeration or grid size bound occurs in these statements. -/
namespace PilotThreshold

def excess (x e : Int) : Int := max (x-e) 0
def InBall (e y v : Int) : Prop := -e ≤ y-v ∧ y-v ≤ e
def signed (x : Int) (p : Bool) : Int := if p then x else -x

theorem threeBalls (e u v w : Int) (_he : 0 ≤ e)
    (h1 : -2*e ≤ u-v ∧ u-v ≤ 2*e)
    (h2 : -2*e ≤ v-w ∧ v-w ≤ 2*e)
    (h3 : -2*e ≤ u-w ∧ u-w ≤ 2*e) :
    ∃ t, InBall e t u ∧ InBall e t v ∧ InBall e t w := by
  refine ⟨max u (max v w) - e, ?_⟩
  unfold InBall; omega

/-- One common report on the two largest retained axes for all three sign
paths (++), (-+), (--). Offsets per world, not separate per axis. -/
theorem exceptionalReport (e B x y : Int) (he : 0 ≤ e) (hB : B ≤ e)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : excess x e + excess y e ≤ B) :
    let a := -(excess x e + excess y e);
    let b := excess x e - excess y e;
    let c := excess x e + excess y e;
    -B ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ B ∧
    ∃ u v, (InBall e u (x+a) ∧ InBall e v (y+a)) ∧
       (InBall e u (-x+b) ∧ InBall e v (y+b)) ∧
       (InBall e u (-x+c) ∧ InBall e v (-y+c)) := by
  dsimp only
  let X := excess x e
  let Y := excess y e
  have X0 : 0 ≤ X := by dsimp [X,excess]; omega
  have Y0 : 0 ≤ Y := by dsimp [Y,excess]; omega
  have Xcap : x-e ≤ X ∧ X ≤ x := by dsimp [X,excess]; omega
  have Ycap : y-e ≤ Y ∧ Y ≤ y := by dsimp [Y,excess]; omega
  change X+Y ≤ B at h
  change -B ≤ -(X+Y) ∧ -(X+Y) ≤ X-Y ∧ X-Y ≤ X+Y ∧ X+Y ≤ B ∧ _
  obtain ⟨u,hu⟩ := threeBalls e (x + -(X+Y)) (-x+(X-Y)) (-x+(X+Y)) he
    (by constructor <;> omega) (by constructor <;> omega) (by constructor <;> omega)
  obtain ⟨v,hv⟩ := threeBalls e (y + -(X+Y)) (y+(X-Y)) (-y+(X+Y)) he
    (by constructor <;> omega) (by constructor <;> omega) (by constructor <;> omega)
  exact ⟨by omega, by omega, by omega, h, u,v, ⟨hu.1,hv.1⟩,
    ⟨hu.2.1,hv.2.1⟩, ⟨hu.2.2,hv.2.2⟩⟩

theorem tailFits (e H w z : Int) (p : Bool) (hw : 0≤w)
    (h : w+H≤e) (hz : -H≤z ∧ z≤H) : InBall e 0 (signed w p+z) := by
  cases p <;> simp [InBall,signed] <;> omega

theorem fixedFits (e t z : Int) (h : -e≤z ∧ z≤e) :
    InBall e t (t+z) := by unfold InBall; omega

/-- One report on all remaining ordinary axes: choose the offset from the
largest sign; all other signs can independently have either polarity. -/
theorem ordinaryReport (e B x y : Int) (p : Bool) (he : 0≤e) (hB : 0≤B ∧ B≤e)
    (hxy : 0≤y ∧ y≤x) (hx : x≤e+B) (hs : x+y≤2*e) :
    ∃ z, (-B≤z ∧ z≤B) ∧ InBall e 0 (signed x p+z) ∧
      (∀ w q, 0≤w → w≤y → InBall e 0 (signed w q+z)) ∧
      (∀ t, InBall e t (t+z)) := by
  let H := excess x e
  have c : 0≤H ∧ H≤B ∧ y+H≤e ∧ 0≤x-H ∧ x-H≤e := by
    dsimp [H,excess]; omega
  let z := if p then -H else H
  have hz : -H≤z ∧ z≤H := by cases p <;> simp [z] <;> omega
  refine ⟨z,⟨by omega, by omega⟩,?_,?_,?_⟩
  · cases p <;> simp [signed,z,InBall] <;> omega
  · intro w q hw hwy; exact tailFits e H w z q hw (by omega) hz
  · intro t; exact fixedFits e t z (by constructor <;> omega)

theorem largestCap (k x e B S : Int) (hk : 0≤k) (hs : (k+1)*x≤S)
    (hc : S≤(k+1)*(e+B)) : x≤e+B := by
  apply Classical.byContradiction; intro h
  have := Int.mul_lt_mul_of_pos_left (show e+B<x by omega) (show 0<k+1 by omega)
  omega

/-- An exceptional pair costs strictly more than (k+2)e. -/
theorem exceptionalCharge (k x y e S : Int) (hk : 0≤k) (hy : y≤x)
    (hpair : 2*e<x+y) (hs : (k+1)*x+y≤S) : (k+2)*e<S := by
  have hx : e<x := by omega
  have H := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hx) hk
  simp only [Int.add_mul, Int.one_mul] at *
  omega

theorem exceptionalCount (k e B S : Int) (hs : (k+2)*e<S)
    (hc : S≤(k+1)*(e+B)) : e < (k+1)*B := by
  simp only [Int.mul_add, Int.add_mul, Int.one_mul] at *
  omega

theorem exceptionalPairCap (k x y e B S : Int) (hk : 0≤k)
    (hy : y≤x) (hs : (k+1)*x+y≤S) (hc : S≤(k+1)*(e+B))
    (dim : k*B≤2*e) : x+y≤2*e+B := by
  apply Classical.byContradiction; intro bad
  have H1 := Int.mul_lt_mul_of_pos_left (show 2*e+B < x+y by omega) (show 0<k+2 by omega)
  have H2 := Int.mul_le_mul_of_nonneg_left hy hk
  simp only [Int.mul_add, Int.add_mul, Int.one_mul, Int.mul_assoc] at *
  rw [show 2*e = e+e by omega] at H1
  simp only [Int.mul_add,Int.add_mul] at *
  omega

theorem offsetCap (e B x y : Int) (hy : y≤x) (hB : 0≤B) (hx : x≤e+B)
    (hs : x+y≤2*e+B) : excess x e + excess y e ≤ B := by
  unfold excess; omega

/-- At a first exception, all other free axes fit a common zero report
simultaneously, for each of the three shared offsets. -/
theorem exceptionalTailCap (k x y w e B S : Int) (hk : 1≤k) (_he : 0≤e)
    (hxy : y≤x) (hwy : w≤y) (hp : 2*e<x+y)
    (hs : (k+1)*x+y+w ≤ S) (hc : S≤(k+1)*(e+B))
    (dim : (k+1)*B ≤ 2*e) : w+excess x e+excess y e≤e := by
  have hxe : e<x := by omega
  have h1 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hxe) (show 0≤k-1 by omega)
  simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.mul_add] at *
  unfold excess
  by_cases hye : e<y <;> omega

/-- After discarding one additional axis in the second exception, the
ordinary report works on what is left. k is the provisional count. -/
theorem secondPairCap (k x y e B S : Int) (hk : 0≤k)
    (hy : y≤x) (hs : (k+2)*x+y≤S) (hc : S≤(k+1)*(e+B))
    (dim : (k+1)*B≤2*e) : x+y ≤ 2*e := by
  apply Classical.byContradiction; intro hh
  have hx : e<x := by omega
  have h1 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hx) (show 0≤k+1 by omega)
  simp only [Int.add_mul, Int.one_mul, Int.mul_add] at *
  omega

theorem dimCap (r n e B : Int) (hB : 0≤B) (dim : (n-2)*B ≤ 2*e)
    (hr : r≤n-2) : r*B≤2*e :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_right hr hB) dim

theorem jointPrice (k l n e B S U : Int) (hB : 0≤B ∧ B≤e)
    (dim : (n-2)*B≤2*e) (hr : k+l+1 ≤ n-1)
    (hs : (k+2)*e<S) (hu : (l+2)*e<U) : (k+l+1)*(e+B)<S+U := by
  have hh := Int.mul_le_mul_of_nonneg_right hr hB.1
  simp only [Int.add_mul, Int.one_mul, Int.sub_mul, Int.mul_add] at *
  omega

theorem noThird (k l n e B : Int) (hB : 0≤B) (dim : (n-2)*B ≤ 2*e)
    (h1 : e<(k+1)*B) (h2 : e<(l+1)*B) : n-(k+l+1) ≤ 2 := by
  apply Classical.byContradiction; intro bad
  have h3 := Int.mul_le_mul_of_nonneg_right (show k+1+(l+1)≤n-2 by omega) hB
  simp only [Int.add_mul, Int.one_mul] at *
  omega

theorem twoAxesNoException (k e B : Int) (hB : 0≤B ∧ B≤e)
    (hcount : e<(k+1)*B) (keptTwo : k+2≤2) : False := by
  have h := Int.mul_le_mul_of_nonneg_right (show k+1≤1 by omega) hB.1
  simp only [Int.one_mul] at h; omega

theorem settle (e B n m cost spent : Int) (hp : (n-m)*(e+B) ≤ spent)
    (hc : m*(e+B)<cost) : n*(e+B)<spent+cost := by
  rw [Int.sub_mul] at hp; omega

end PilotThreshold
#print axioms PilotThreshold.threeBalls
#print axioms PilotThreshold.exceptionalReport
#print axioms PilotThreshold.tailFits
#print axioms PilotThreshold.fixedFits
#print axioms PilotThreshold.ordinaryReport
#print axioms PilotThreshold.largestCap
#print axioms PilotThreshold.exceptionalCharge
#print axioms PilotThreshold.exceptionalCount
#print axioms PilotThreshold.exceptionalPairCap
#print axioms PilotThreshold.offsetCap
#print axioms PilotThreshold.exceptionalTailCap
#print axioms PilotThreshold.secondPairCap
#print axioms PilotThreshold.dimCap
#print axioms PilotThreshold.jointPrice
#print axioms PilotThreshold.noThird
#print axioms PilotThreshold.twoAxesNoException
#print axioms PilotThreshold.settle
