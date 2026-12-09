import Std
set_option autoImplicit false

namespace PassiveBlindProbe

def GateChange (realTarget tau halfStep : Int) : Int :=
  (realTarget-tau-halfStep)*(realTarget-tau-halfStep) -
  (realTarget-tau+halfStep)*(realTarget-tau+halfStep)

theorem gateChangeIdentity (x t b : Int) :
    GateChange x t b = -(4*(b*(x-t))) := by
  simp only [GateChange,Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add]
  rw [Int.mul_comm t x, Int.mul_comm b x, Int.mul_comm b t]
  omega

theorem gateSigns (x t b : Int) (hb : 0<b) :
    GateChange x t b≤0 ↔ t≤x := by
  rw [gateChangeIdentity]
  by_cases h : t≤x
  · have hp := Int.mul_nonneg (by omega : 0≤b) (by omega : 0≤x-t)
    omega
  · have hp := Int.mul_pos hb (by omega : 0<t-x)
    rw [Int.mul_sub] at hp ⊢
    omega

private theorem sumAppend (xs ys : List Int) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,Int.add_assoc]

private theorem reversePreservesSum (xs : List Int) : xs.reverse.sum=xs.sum := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    simp [sumAppend,ih,Int.add_comm]

def corr (xs : List Int) (k : Nat) : Int :=
  (List.zipWith (·*·) (xs.take (xs.length-k)) (xs.drop k)).sum

/-- All lag coefficients of the Fourier intensity survive finite reversal. -/
theorem autocorrelationReversal (xs : List Int) (k : Nat) (hk : k≤xs.length) :
    corr xs.reverse k=corr xs k := by
  simp only [corr,List.length_reverse,List.take_reverse,List.drop_reverse]
  rw [show (xs.length-(xs.length-k))=k by omega]
  have hlen : (xs.drop k).length=(xs.take (xs.length-k)).length := by
    simp only [List.length_drop,List.length_take]
    omega
  rw [← List.reverse_zipWith hlen,reversePreservesSum,List.zipWith_comm_of_comm Int.mul_comm]

/-- Formal normal forms a+bz with the identity z² = t z-1. -/
def mulByZ (t : Int) (a : Int × Int) : Int × Int := (-a.2,a.1+t*a.2)

def ev (t : Int) (xs : List Int) : Int × Int :=
  xs.foldr (fun a y => ((mulByZ t y).1+a,(mulByZ t y).2)) (0,0)

theorem internalConjugatePairAnnihilates (t : Int) :
    ev t [1,-t,1]=(0,0) := by
  simp [ev,mulByZ] <;> omega

theorem antiFactorAnnihilatesAtProbe (t : Int) :
    ev t [1,-(1+t),1+t,-1]=(0,0) := by
  simp [ev,mulByZ]
  constructor <;> omega

def plusTaps : List Int := [2,-1,1,1]
def minusTaps : List Int := [1,1,-1,2]

theorem toyReversal : plusTaps.reverse=minusTaps := by decide

theorem toySameIntensity (k : Nat) (hk : k≤4) :
    corr plusTaps k=corr minusTaps k := by
  rw [← toyReversal]
  exact (autocorrelationReversal plusTaps k hk).symm

theorem toySameDC : plusTaps.sum=3 ∧ minusTaps.sum=3 := by decide

theorem toySharedPilot : ev 1 plusTaps=(0,0) ∧ ev 1 minusTaps=(0,0) := by decide

theorem toyDiscriminatingProbe :
    ev 0 plusTaps=(1,-2) ∧ ev 0 minusTaps=(2,-1) := by decide

theorem toyTargetFlip :
    (ev (-2) plusTaps).1-(ev (-2) plusTaps).2=3 ∧
    (ev (-2) minusTaps).1-(ev (-2) minusTaps).2=(-3) := by decide

theorem toyPassivityAndGlobalMargin (N a b c : Int)
    (hN : 0<N) (ha : a≤N) (hb : -N≤b) (hc : -N≤c) :
    (plusTaps.map Int.natAbs).sum=5 ∧
    (minusTaps.map Int.natAbs).sum=5 ∧
    (-84)*N < 32*(2*N-a+b+c) := by
  refine ⟨by decide,by decide,?_⟩
  omega

theorem toyScaledLossWitness :
    GateChange 0 (-7) 2=(-56) ∧
    GateChange 8 (-7) 2=(-120) ∧
    GateChange (-8) (-7) 2=8 := by decide

theorem quadraticSafetyTouch (x N : Int) :
    8*(2*x*x+x*N-N*N)+9*(N*N)=(4*x+N)*(4*x+N) := by
  have c1 : 8*(2*x*x)=16*(x*x) := by
    calc
      _ = (8*2)*(x*x) := by ac_rfl
      _ = _ := rfl
  have c2 : (4*x)*(4*x)=16*(x*x) := by
    calc
      _ = (4*4)*(x*x) := by ac_rfl
      _ = _ := rfl
  have c3 : (4*x)*N=4*(x*N) := by ac_rfl
  have c4 : N*(4*x)=4*(x*N) := by ac_rfl
  rw [Int.mul_sub 8 (2*x*x+x*N) (N*N), Int.mul_add 8 (2*x*x) (x*N), c1,
      Int.mul_add (4*x+N) (4*x) N, Int.add_mul (4*x) N (4*x), Int.add_mul (4*x) N N,
      c2,c3,c4]
  omega

theorem exactWeakWitness (a : Int) (ha : 0<a) : 11*a<16*a := by omega

#print axioms gateChangeIdentity
#print axioms gateSigns
#print axioms autocorrelationReversal
#print axioms internalConjugatePairAnnihilates
#print axioms antiFactorAnnihilatesAtProbe
#print axioms toyReversal
#print axioms toySameIntensity
#print axioms toySameDC
#print axioms toySharedPilot
#print axioms toyDiscriminatingProbe
#print axioms toyTargetFlip
#print axioms toyPassivityAndGlobalMargin
#print axioms toyScaledLossWitness
#print axioms quadraticSafetyTouch
#print axioms exactWeakWitness

end PassiveBlindProbe
