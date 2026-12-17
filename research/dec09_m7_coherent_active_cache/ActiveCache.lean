import Std

abbrev Vec := Int × Int
def det (u v : Vec) := u.1*v.2-u.2*v.1
def dot (u v : Vec) := u.1*v.1+u.2*v.2

theorem projectionInterpolation (p q w x : Vec) :
    det p q * dot w x = det w q * dot p x + det p w * dot q x := by
  simp only [det,dot,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,
    Int.mul_left_comm,Int.mul_comm]
  omega

def iabs (x : Int) := max x (-x)

theorem boxDifferenceDiamond (p q e : Int)
    (hp : -e≤p ∧ p≤e) (hq : -e≤q ∧ q≤e) :
    iabs (p+q)+iabs (p-q) ≤ 2*e := by
  simp only [iabs, Int.max_def]
  split <;> split <;> omega

theorem binGap (x y i j w : Int)
    (hw : 0≤w)
    (hx : i*w≤x ∧ x<(i+1)*w) (hy : j*w≤y ∧ y<(j+1)*w)
    (hd : i+2≤j) : w<y-x := by
  have ht := Int.mul_le_mul_of_nonneg_right hd hw
  simp only [Int.add_mul,Int.one_mul] at hx ht
  change i*w+2*w≤j*w at ht
  omega

theorem tripleBinGap (x y i j w : Int)
    (hw : 0≤w)
    (hx : i*w≤x ∧ x<(i+1)*w) (hy : j*w≤y ∧ y<(j+1)*w)
    (hd : i+3≤j) : 2*w<y-x := by
  have ht := Int.mul_le_mul_of_nonneg_right hd hw
  simp only [Int.add_mul,Int.one_mul] at hx ht
  change i*w+3*w≤j*w at ht
  omega

def cacheColor (i j : Int) := (i+3*j)%8

theorem colorInjectOnAllowedDifferences (i j k l : Int)
    (h : -2≤i-k ∧ i-k≤2) (v : -2≤j-l ∧ j-l≤2)
    (c1 : ¬ (i-k=2 ∧ j-l=2)) (c2 : ¬ (i-k=(-2) ∧ j-l=(-2)))
    (hh : cacheColor i j = cacheColor k l) : i=k ∧ j=l := by
  unfold cacheColor at hh
  have bound : -8 < (i-k)+3*(j-l) ∧ (i-k)+3*(j-l)<8 := by omega
  have hh0 : (i-k)+3*(j-l)=0 := by omega
  omega

theorem roundedEstimateDiamond (u v e : Int)
    (hu : -e≤u ∧ u≤e) (hv : -e≤v ∧ v≤e) :
    iabs (u+v)+iabs (u-v) ≤ 2*e :=
  boxDifferenceDiamond u v e hu hv

theorem dotStableUnderLegalInterpolate (a b p q D η : Int)
    (hD : 0 ≤ D) (ha : iabs a≤D) (hb : iabs b≤D)
    (h : iabs p + iabs q ≤ η) :
    -(D*η) ≤ a*p+b*q ∧ a*p+b*q ≤ D*η := by
  have h_a : a.natAbs ≤ D.natAbs := by
    simp only [iabs, Int.max_def] at ha
    split at ha <;> omega
  have h_b : b.natAbs ≤ D.natAbs := by
    simp only [iabs, Int.max_def] at hb
    split at hb <;> omega
  have hη : p.natAbs+q.natAbs≤η.natAbs := by
    simp only [iabs, Int.max_def] at h
    split at h <;> split at h <;> omega
  have hη0 : 0≤η := by
    simp only [iabs, Int.max_def] at h
    split at h <;> split at h <;> omega
  have ht : (a*p+b*q).natAbs ≤ (D*η).natAbs := by
    have h_sum := Int.natAbs_add_le (a*p) (b*q)
    simp only [Int.natAbs_mul] at h_sum ⊢
    have h1 := Nat.mul_le_mul_right p.natAbs h_a
    have h2 := Nat.mul_le_mul_right q.natAbs h_b
    have h3 := Nat.mul_le_mul_left D.natAbs hη
    rw [Nat.mul_add] at h3
    omega
  have hDη := Int.mul_nonneg hD hη0
  omega

def axis (g : Fin 3) : Vec := if g=0 then (5,0) else if g=1 then (3,4) else (3,-4)
def sourcePoint (g : Fin 3) (s : Bool) : Vec :=
  let a := axis g
  let sg : Int := if s then 1 else -1
  (100*(Int.ofNat g.val)+3*sg*a.1,3*sg*a.2)

def readGap (g a : Fin 3) : Nat := (dot (axis a) (sourcePoint g true)-dot (axis a) (sourcePoint g false)).natAbs

theorem onlyOwnAxisSeparates : ∀ g a : Fin 3,
    (if g=a then readGap g a = 150 else readGap g a ≤ 90) := by decide

theorem firstReportRoutesAll : ∀ g h : Fin 3, ∀ s t : Bool, g≠h →
    100 < (dot (axis 0) (sourcePoint g s)-dot (axis 0) (sourcePoint h t)).natAbs := by decide

theorem distinctWithinPairTargets : ∀ g : Fin 3,
    10 < ((sourcePoint g true).1-(sourcePoint g false).1).natAbs := by decide

#print axioms projectionInterpolation
#print axioms boxDifferenceDiamond
#print axioms binGap
#print axioms tripleBinGap
#print axioms colorInjectOnAllowedDifferences
#print axioms roundedEstimateDiamond
#print axioms dotStableUnderLegalInterpolate
#print axioms onlyOwnAxisSeparates
#print axioms firstReportRoutesAll
#print axioms distinctWithinPairTargets
