import Std
set_option autoImplicit false
namespace TubeAudit

/-- Clearing the denominator in the squared-noise budget at gain 1-r^2.
    n/d represents r^2, and the bias RMS cap is r^2. -/
theorem gainBudget (n d : Int) (hn : 0≤n) (hnd : n≤d) :
    n*(d-n)*(d-n)+n*n*d≤n*d*d := by
  have h := Int.mul_nonneg (Int.mul_nonneg hn hn) (show 0≤d-n by omega)
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at h ⊢
  omega

theorem exactSquaredBiasCoefficient :
    (1+48:Nat) < 192 ∧ 3072/64=48 ∧ 3072/16=192 := by decide

theorem densityPolynomialIntegrals :
    (16*(10-15+6):Int)*15=8*30 ∧ (30*4:Nat)/3=40 := by decide

theorem oracleScoreBudget :
    (1:Nat)*16-1=15 ∧ (15:Nat)<16 := by decide

theorem rareOutside (q q0 displacement halfwidth center cap : Int)
    (hq : q0+displacement-halfwidth ≤ q)
    (hc : center ≤ q0+cap)
    (hg : halfwidth+cap < displacement) :
    cap+halfwidth < displacement ∧ 0 < q-center := by omega

theorem wideSeparation (q q0 displacement halfwidth center offset width : Int)
    (hq : q0+displacement-halfwidth≤q)
    (hc : center≤q0+offset)
    (hg : halfwidth+offset+width<displacement) :
    width<q-center := by omega

theorem cellBiasSquareSmall (base rare total : Int)
    (hb : 3072*base≤total) (hr : 64*rare≤total) (ht : 0≤total) :
    16*(base+rare)≤total := by omega

#print axioms gainBudget
#print axioms exactSquaredBiasCoefficient
#print axioms densityPolynomialIntegrals
#print axioms oracleScoreBudget
#print axioms rareOutside
#print axioms wideSeparation
#print axioms cellBiasSquareSmall
end TubeAudit
