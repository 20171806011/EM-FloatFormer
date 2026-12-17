import Std
set_option autoImplicit false

namespace SequentialDeadlines

def harmonicNum (j : Nat) : Int := (3:Int)^j-1

theorem likelihoodBoundaryRecurrence (j : Nat) :
    harmonicNum (j+2)+3*harmonicNum j=4*harmonicNum (j+1) := by
  simp only [harmonicNum, Int.pow_succ, Int.sub_mul, Int.mul_sub]
  have h₃ : 3*((3:Int)^j) = ((3:Int)^j)*3 := Int.mul_comm _ _
  have h₄ : 4*(((3:Int)^j)*3) = ((3:Int)^j)*12 := by
    rw [Int.mul_comm 4, Int.mul_assoc]
    rfl
  have h₉ : (((3:Int)^j)*3)*3 = ((3:Int)^j)*9 := by
    rw [Int.mul_assoc]
    rfl
  omega

theorem likelihoodBoundaryLeft (n : Nat) : harmonicNum 0=0*n := by
  simp [harmonicNum]

private theorem pow3Add (j u : Nat) :
    (3:Int)^(j+u)= (3:Int)^j*(3:Int)^u := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

theorem likelihoodBoundaryRight (j u : Nat) :
    3^u*harmonicNum j ≤ harmonicNum (j+u) := by
  have h : 1 ≤ (3:Int)^u := by
    induction u with
    | zero => decide
    | succ u ih =>
      rw [Int.pow_succ]
      omega
  simp only [harmonicNum, pow3Add, Int.mul_sub, Int.mul_one]
  rw [Int.mul_comm ((3:Int)^u) ((3:Int)^j)]
  omega

def expNum (n j : Nat) : Int := 2*((j:Int)*harmonicNum n-(n:Int)*harmonicNum j)

theorem nullExpectedBound (n j : Nat) :
    expNum n j ≤ 2*(j:Int)*harmonicNum n := by
  have h : 0 ≤ harmonicNum j := by
    have h' : 1 ≤ (3:Int)^j := by
      induction j with
      | zero => decide
      | succ j ih =>
        rw [Int.pow_succ]
        omega
    simp only [harmonicNum]
    omega
  have hn : 0 ≤ (n:Int)*harmonicNum j := Int.mul_nonneg (by omega) h
  simp only [expNum, Int.mul_sub, Int.mul_assoc]
  omega

theorem expectedBoundaryEndpoints (n : Nat) : expNum n 0=0 ∧ expNum n n=0 := by
  simp [expNum,harmonicNum]

theorem delayAndFalseAlarmBudget
    (f miss timeout δ : Int) (hf : f+f ≤ δ)
    (hm : 4*miss ≤ δ) (ht : 4*timeout ≤ δ) :
    f+miss+timeout ≤ δ := by omega

theorem stoppingMomentBound
    (g b c spent favorableExit overshoot : Int)
    (hg : g*spent ≤ b+overshoot) (h : overshoot ≤ c*favorableExit)
    (hc : 0 ≤ c) (hp : favorableExit ≤ 1) :
    g*spent ≤ b+c := by
  have hh := Int.mul_le_mul_of_nonneg_left hp hc
  simp at hh
  omega

theorem changedCostDecomposition (b logK over : Int) :
    (b+logK)+over = (b+over)+logK := by omega

theorem capThresholdPreservesMargin (I A m : Int) (h : 2*A ≤ m*I) :
    m*I-A ≥ A ∧ 2*(m*I-A) ≥ m*I := by omega

#print axioms likelihoodBoundaryRecurrence
#print axioms likelihoodBoundaryLeft
#print axioms likelihoodBoundaryRight
#print axioms nullExpectedBound
#print axioms expectedBoundaryEndpoints
#print axioms delayAndFalseAlarmBudget
#print axioms stoppingMomentBound
#print axioms changedCostDecomposition
#print axioms capThresholdPreservesMargin

end SequentialDeadlines
