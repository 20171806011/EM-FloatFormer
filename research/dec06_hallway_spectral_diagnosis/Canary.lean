import Std
namespace SpectralCanary

def crossSquared (zr zi : Int) : Int :=
  let re := 1+zr-zr*zr+zi*zi
  let im := zi-2*zr*zi
  re*re+im*im

theorem gridValues :
    (crossSquared 1 0, crossSquared 0 1, crossSquared (-1) 0, crossSquared 0 (-1))
      = (1,5,1,5) := by decide

theorem strictCrossVsSelf : crossSquared 0 1 < 3*3 := by decide

def closure (l m r : Int) := l*r*(m*m)

theorem closureOpposite : closure 1 1 1 = 1 ∧ closure 1 1 (-1) = -1 := by decide

theorem signPivotCollapse :
    ((1:Int).natAbs, (1:Int).natAbs, (-1:Int).natAbs) =
    ((1:Int).natAbs, (1:Int).natAbs, (1:Int).natAbs) := by decide

#print axioms gridValues
#print axioms strictCrossVsSelf
#print axioms closureOpposite
#print axioms signPivotCollapse
end SpectralCanary
