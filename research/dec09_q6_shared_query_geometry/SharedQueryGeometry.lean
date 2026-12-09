import Std
set_option autoImplicit false

namespace SharedQueryGeometry

def near (e x p : Int) : Prop := x-e≤p ∧ p≤x+e

theorem numericDiameter (e x y p : Int) (hx : near e x p) (hy : near e y p) :
    y-x≤2*e ∧ x-y≤2*e := by
  unfold near at *
  omega

theorem separationAcrossCoarseCells (e c d x y : Int) (he : 0<e)
    (hcd : 4*e≤d-c) (hx : 2*(x-c)≤e) (hy : 2*(d-y)≤e) :
    2*e<y-x := by omega

/-- A grid point chosen from a predeclared lattice witnesses opposite order. -/
theorem fixedGridSeparates (u v D eta mesh : Int)
    (hm : 0<mesh) (hD : mesh≤D) (he : eta≤D) (h : 4*D≤v-u) :
    ∃ t : Int, t%mesh=0 ∧ u+eta<t ∧ t<v-eta := by
  let z := u+2*D
  let t := z-z%mesh
  have h1 := Int.emod_nonneg z (by omega : mesh≠0)
  have h2 := Int.emod_lt_of_pos z hm
  have hz : z=u+2*D := rfl
  have ht : t=z-z%mesh := rfl
  refine ⟨t,?_,by omega,by omega⟩
  simp [t,Int.sub_emod]

theorem physicalThresholdUsesTheSameAnchor (a u t : Int) :
    a*u-a*t=a*(u-t) := by rw [Int.mul_sub]

/-- The two anchors may differ; positivity and the minimum scale suffice. -/
theorem physicalRankConflict (M a b u v t eta : Int)
    (hM : 0<M) (ha : M≤a) (hb : M≤b) (he : 0≤eta)
    (h1 : u+eta<t) (h2 : t<v-eta) :
    a*(u-t)< -(M*eta) ∧ M*eta < b*(v-t) := by
  have h1' := Int.mul_lt_mul_of_pos_left (by omega : eta<t-u) hM
  have h2' := Int.mul_lt_mul_of_pos_left (by omega : eta<v-t) hM
  have h3 := Int.mul_le_mul_of_nonneg_right ha (by omega : 0≤t-u)
  have h4 := Int.mul_le_mul_of_nonneg_right hb (by omega : 0≤v-t)
  simp only [Int.mul_sub] at h1' h2' h3 h4 ⊢
  omega

/-- Product bounds for the numeric packed representatives. -/
theorem boundedProduct (M d x y : Int)
    (hd : 0≤d) (hx : -M≤x ∧ x≤M) (hy : -d≤y ∧ y≤d) :
    -(M*d)≤x*y ∧ x*y≤M*d := by
  by_cases hp : 0≤x
  · have l := Int.mul_le_mul_of_nonneg_left hy.1 hp
    have u := Int.mul_le_mul_of_nonneg_left hy.2 hp
    have w := Int.mul_le_mul_of_nonneg_right hx.2 hd
    rw [Int.mul_neg] at l
    omega
  · have hn : 0≤ -x := by omega
    have l := Int.mul_le_mul_of_nonneg_left hy.1 hn
    have u := Int.mul_le_mul_of_nonneg_left hy.2 hn
    have w := Int.mul_le_mul_of_nonneg_right (by omega : -x≤M) hd
    simp only [Int.mul_neg,Int.neg_mul,Int.neg_neg] at l u w
    omega

theorem anchoredPredictionBound (M d a b x y : Int)
    (hd : 0≤d)
    (ha : -(2*M)≤a ∧ a≤2*M) (hy : -M≤y ∧ y≤M)
    (h1 : -d≤x-y ∧ x-y≤d) (h2 : -d≤a-b ∧ a-b≤d) :
    -(3*(M*d))≤a*x-b*y ∧ a*x-b*y≤3*(M*d) := by
  have k1 := boundedProduct (2*M) d a (x-y) hd ha h1
  have k2 := boundedProduct M d y (a-b) hd hy h2
  rw [Int.mul_assoc] at k1
  simp only [Int.mul_sub,Int.mul_comm y a,Int.mul_comm y b] at k1 k2
  omega

theorem fineRankReadout (M a u t uh eta : Int)
    (ha : 0≤a ∧ a≤2*M) (he : 0≤eta)
    (hphase : 2*(u-uh)≤eta) (htrue : M*eta<a*(u-t)) :
    t<uh := by
  by_cases ht : t<uh
  · exact ht
  exfalso
  have bound := Int.mul_le_mul_of_nonneg_left (by omega : 2*(u-t)≤eta) ha.1
  have gain := Int.mul_le_mul_of_nonneg_right ha.2 he
  rw [Int.mul_left_comm a 2 (u-t)] at bound
  rw [Int.mul_assoc] at gain
  omega

theorem sameRankBinHasNoOpposingSign (h j k u v : Int) (hh : 0≤h)
    (hu : j*h≤u ∧ u<(j+1)*h) (hv : j*h≤v ∧ v<(j+1)*h) :
    ¬ (u<k*h ∧ k*h<v) := by
  rintro ⟨lo,hi⟩
  by_cases hk : k≤j
  · have w := Int.mul_le_mul_of_nonneg_right hk hh
    omega
  · have w := Int.mul_le_mul_of_nonneg_right (by omega : j+1≤k) hh
    omega

/-- Same per-row leakage energy, different joint spectrum. -/
def commonGram (e b x y : Int) : Int×Int :=
  ((e*e+b*b)*x+b*b*y,b*b*x+(e*e+b*b)*y)

def independentGram (e b x y : Int) : Int×Int :=
  ((e*e+b*b)*x,(e*e+b*b)*y)

theorem commonLeakageSpectralContrast (e b : Int) :
    commonGram e b 1 1=(e*e+2*(b*b),e*e+2*(b*b)) ∧
    commonGram e b 1 (-1)=(e*e,-(e*e)) ∧
    independentGram e b 1 1=(e*e+b*b,e*e+b*b) ∧
    independentGram e b 1 (-1)=(e*e+b*b,-(e*e+b*b)) := by
  simp only [commonGram,independentGram,Int.mul_one,Int.mul_neg,Int.mul_neg_one,Prod.mk.injEq]
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial, trivial⟩

#print axioms numericDiameter
#print axioms separationAcrossCoarseCells
#print axioms fixedGridSeparates
#print axioms physicalThresholdUsesTheSameAnchor
#print axioms physicalRankConflict
#print axioms boundedProduct
#print axioms anchoredPredictionBound
#print axioms fineRankReadout
#print axioms sameRankBinHasNoOpposingSign
#print axioms commonLeakageSpectralContrast

end SharedQueryGeometry
