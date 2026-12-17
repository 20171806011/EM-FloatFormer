import Std
set_option autoImplicit false
namespace TwoRead

def square (x : Int) := x*x

theorem squareNonnegative (x : Int) : 0≤square x := by
  unfold square
  by_cases h : 0≤x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem signedBranchesSquares (x y : Int) :
    square (y-x)+square (y+x)=2*(square x+square y) := by
  simp [square,Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,Int.mul_comm]
  omega

theorem oneReflectionBranchHasSmallSlope (x y unit : Int)
    (hu : square x+square y=square unit) :
    square (y-x)≤square unit ∨ square (y+x)≤square unit := by
  have hh:=signedBranchesSquares x y
  rw [hu] at hh
  omega

theorem spanAdmitsCommonReport (l u eta : Int) (hs : u-l≤2*eta) :
    ∃ y : Int, ∀ x, l≤x → x≤u → -2*eta≤2*x-y ∧ 2*x-y≤2*eta := by
  refine ⟨l+u,?_⟩
  intro x hl hu
  omega

theorem sameInitialReportForBothReflections (c s : Int) (hs : 0≤s) :
    (-s≤(c-s)-c ∧ (c-s)-c≤s) ∧ (-s≤(c+s)-c ∧ (c+s)-c≤s) := by omega

theorem stationaryPointFitsLongSubarc (l u p width : Int)
    (hp : l≤p ∧ p≤u) (hw : 0≤width ∧ width≤u-l) :
    ∃ a : Int, l≤a ∧ a+width≤u ∧ a≤p ∧ p≤a+width ∧
      (∀ x, a≤x → x≤a+width → -width≤x-p ∧ x-p≤width) := by
  by_cases h : p+width≤u
  · exact ⟨p,by omega,by omega,by omega,by omega,by intro x hx hxx; omega⟩
  · exact ⟨u-width,by omega,by omega,by omega,by omega,by intro x hx hxx; omega⟩

theorem midpointEndsOptimal (l u c : Int) :
    (u-l≤2*(u-c) ∨ u-l≤2*(c-l)) ∧
    (∀ x, l≤x → x≤u → l-u≤2*x-(l+u) ∧ 2*x-(l+u)≤u-l) := by
  exact ⟨by omega,by intro x h₁ h₂; omega⟩

theorem candidateArcNested (l u h1 h2 : Int) (hh : h1≤h2) :
    ∀ x, l+h2≤x → x≤u-h2 → l+h1≤x ∧ x≤u-h1 := by
  intro x h₁ h₂
  omega

theorem compositionStrictAngles (len oneR twoR : Int)
    (h : 4*oneR < len+2*twoR) :
    4*(oneR-twoR) < len-2*twoR := by omega

#print axioms squareNonnegative
#print axioms signedBranchesSquares
#print axioms oneReflectionBranchHasSmallSlope
#print axioms spanAdmitsCommonReport
#print axioms sameInitialReportForBothReflections
#print axioms stationaryPointFitsLongSubarc
#print axioms midpointEndsOptimal
#print axioms candidateArcNested
#print axioms compositionStrictAngles
end TwoRead
