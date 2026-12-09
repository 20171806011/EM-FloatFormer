import Std
set_option autoImplicit false
namespace SharedCause

/-- Differences between two worlds can agree against both effective
    error intervals exactly when the three one-dimensional strips
    for their unknown hardware-difference change overlap. -/
theorem intervalClosure (B E F a b : Int)
    (hB : 0≤B) (hE : 0≤E) (hF : 0≤F) :
    (∃ s : Int, -2*B≤s ∧ s≤2*B ∧ -2*E≤s+a ∧ s+a≤2*E ∧
                  -2*F≤s+b ∧ s+b≤2*F) ↔
    (-2*(B+E)≤a ∧ a≤2*(B+E)) ∧
    (-2*(B+F)≤b ∧ b≤2*(B+F)) ∧
    (-2*(E+F)≤a-b ∧ a-b≤2*(E+F)) := by
  constructor
  · rintro ⟨s,hs⟩
    omega
  · intro h
    refine ⟨max (-2*B) (max (-2*E-a) (-2*F-b)), ?_⟩
    omega

theorem samePathAlias (a B E F : Int)
    (h : -2*B≤a ∧ a≤2*B) (hE : 0≤E) (hF : 0≤F) :
    ∃ s : Int, -2*B≤s ∧ s≤2*B ∧ -2*E≤s+a ∧ s+a≤2*E ∧
                  -2*F≤s+a ∧ s+a≤2*F := by
  exact ⟨-a,by omega⟩

theorem opposedBeatsBypassByGap (lo hi pminus pplus eta : Int) :
    (lo-pminus-eta)-(hi-pplus+eta)=(lo-eta)-(hi+eta)+(pplus-pminus) := by omega

theorem mismatchConsumesGap (lo hi pminus pplus eta skew : Int) :
    (lo-pminus-eta-skew)-(hi-pplus+eta+skew)
      =(lo-eta)-(hi+eta)+(pplus-pminus)-2*skew := by omega

theorem commonHardwareGauge (tx rx p common : Int) :
    (tx+common)-(rx+common)+p=tx-rx+p ∧
      (tx+common)-(rx+common)-p=tx-rx-p := by omega

theorem equalizedReportsScaled (s a b E F : Int)
    (ha : -2*E≤s+a ∧ s+a≤2*E) (hb : -2*F≤s+b ∧ s+b≤2*F) :
    -2*E≤ -(s+a) ∧ -(s+a)≤2*E ∧ -2*F≤ -(s+b) ∧ -(s+b)≤2*F := by omega

/-- All entries scaled by a factor of four relative to the written fixture. -/
theorem conditionalExample :
    let B : Int := 12
    let e : Int := 3
    let y : Int := 0
    let pminus : Int := -4
    let pplus : Int := 4
    let lo:=max (-B) (y-pminus-e)
    let hi:=min B (y-pplus+e)
    lo-e=-2 ∧ hi+e=2 ∧ lo-pminus-e=2 ∧ hi-pplus+e=-2 := by decide

theorem threePhysicalCoefficients :
    ∀ g : Fin 3, let s : Int := Int.ofNat g.val-1
      (1-s)*(1-s) = (if g.val=0 then 4 else if g.val=1 then 1 else 0) := by decide

#print axioms intervalClosure
#print axioms samePathAlias
#print axioms opposedBeatsBypassByGap
#print axioms mismatchConsumesGap
#print axioms commonHardwareGauge
#print axioms equalizedReportsScaled
#print axioms conditionalExample
#print axioms threePhysicalCoefficients
end SharedCause
