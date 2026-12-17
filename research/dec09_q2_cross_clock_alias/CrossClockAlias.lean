import Std
set_option autoImplicit false

namespace CrossClockAlias

/-- Difference of two rational-rate-compatible lifts is a multiple of p.
    The caller supplies the Bézout witness for coprime p, q. -/
theorem rationalRatioPeriod (p q u v k l : Int)
    (bez : u*p+v*q=1) (common : q*k=p*l) :
    k=p*(u*k+v*l) := by
  calc
    k = (u*p+v*q)*k := by rw [bez, Int.one_mul]
    _ = p*(u*k)+v*(q*k) := by
      simp [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ = p*(u*k+v*l) := by
      rw [common, Int.mul_add]
      simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem rationalRatioPeriodAttains (p q h : Int) : q*(p*h)=p*(q*h) := by
  ac_rfl

def phaseTape (modulus slope start index : Int) : Int := (start+slope*index)%modulus

/-- A per-sample integer-turn alias survives every retained sample. -/
theorem fullTapeAlias (M d c k n : Int) :
    phaseTape M (d+k*M) c n=phaseTape M d c n := by
  have h : c+(d+k*M)*n=(c+d*n)+(k*n)*M := by
    simp [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc]
  rw [phaseTape,phaseTape,h,Int.add_emod]
  simp [Int.mul_emod]

/-- A free phase reset absorbs any phase drift over a known lag. -/
theorem resetAbsorbsLag (M f f' t reset : Int) :
    (f*t+reset)%M = (f'*t+(reset+f*t-f'*t))%M := by
  congr 1
  omega

theorem bandDifferencesSharp (a b c d s : Int)
    (hab : a≤b) (hcd : c≤d) :
    (∃ x y : Int, a≤x ∧ x≤b ∧ c≤y ∧ y≤d ∧ y-x=s) ↔
    c-b≤s ∧ s≤d-a := by
  constructor
  · rintro ⟨x,y,hx1,hx2,hy1,hy2,hd⟩
    omega
  · intro h
    by_cases hx : a≤c-s
    · exact ⟨c-s,c,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨a,a+s,by omega,by omega,by omega,by omega,by omega⟩

/-- Algebraic upper bound ties all higher winding intervals to winding zero.
    H integer phase ticks per turn; t nonnegative lag in scaled units. -/
theorem laterWindingCannotIncreaseMargin (g W H t n m : Int)
    (hg : 0≤g) (hW : g≤W) (hH : 0≤H) (hn : 0≤n)
    (hL : n*H+m≤t*g) (hU : t*W≤(n+1)*H-m) :
    (g+W)*m≤g*H := by
  have hleft := Int.mul_le_mul_of_nonneg_left hL (by omega : 0≤W)
  have hright := Int.mul_le_mul_of_nonneg_left hU hg
  have hwind := Int.mul_nonneg (Int.mul_nonneg hn hH) (by omega : 0≤W-g)
  simp only [Int.add_mul,Int.mul_add,Int.mul_sub,Int.one_mul,Int.mul_one,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at hleft hright hwind ⊢
  omega

theorem firstWindingAttainsBalancedBound (g W H t : Int)
    (h : (g+W)*t≤H) : min (g*t) (H-W*t)=g*t := by
  rw [Int.add_mul] at h
  omega

theorem boundaryReportsCanCoincide (l u e : Int) (hl : l≤u) (h : u-l≤2*e) :
    ∃ y, l-e≤y ∧ y≤l+e ∧ u-e≤y ∧ y≤u+e := by
  exact ⟨l+e,by omega,by omega,by omega,by omega⟩

theorem closedFrequencyPairHasNoCommonTarget (l u e : Int) (h : 2*e<u-l) :
    ¬ ∃ z, l-e≤z ∧ z≤l+e ∧ u-e≤z ∧ z≤u+e := by
  rintro ⟨z,a,b,c,d⟩
  omega

/-- Frequencies 250 and 3250 at 1000/1500 Hz produce two identical tapes. -/
theorem concreteTwoClockAlias (n : Int) :
    phaseTape 1000 250 13 n=phaseTape 1000 3250 13 n ∧
    phaseTape 1500 250 49 n=phaseTape 1500 3250 49 n := by
  constructor
  · exact (fullTapeAlias 1000 250 13 3 n).symm
  · exact (fullTapeAlias 1500 250 49 2 n).symm

/-- Same physical lag can maximize the margin yet fail the tighter Hz target. -/
theorem fixedFixtureLagTrade :
    (40:Int)*100<6120*4 ∧
    3*8000+320<2990*9 ∧ 3130*9<4*8000-320 ∧
    320≤40*9 ∧ 130*9<8000-320 := by decide

#print axioms rationalRatioPeriod
#print axioms rationalRatioPeriodAttains
#print axioms fullTapeAlias
#print axioms resetAbsorbsLag
#print axioms bandDifferencesSharp
#print axioms laterWindingCannotIncreaseMargin
#print axioms firstWindingAttainsBalancedBound
#print axioms boundaryReportsCanCoincide
#print axioms closedFrequencyPairHasNoCommonTarget
#print axioms concreteTwoClockAlias
#print axioms fixedFixtureLagTrade
end CrossClockAlias
