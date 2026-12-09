import Std
set_option autoImplicit false
namespace SharedBlind

/-- Transfer from a partial slot to another while staying within both caps.
    The numerator when both contain events cannot increase. -/
theorem transferProduct (L a b d : Int) (hab : b ≤ a) (hd : 0 ≤ d) :
    (L-(a+d))*(L-(b-d)) ≤ (L-a)*(L-b) := by
  have h : 0 ≤ d*(a-b+d) := Int.mul_nonneg hd (by omega)
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
    Int.mul_left_comm,Int.mul_comm] at h ⊢
  omega

theorem strictTransferProduct (L a b d : Int) (hab : b ≤ a) (hd : 0 < d) :
    (L-(a+d))*(L-(b-d)) < (L-a)*(L-b) := by
  have h : 0 < d*(a-b+d) := Int.mul_pos hd (by omega)
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
    Int.mul_left_comm,Int.mul_comm] at h ⊢
  omega

/-- Equal contribution when each one-event placement is equally likely. -/
theorem oneEventNumeratorInvariant (L a b d : Int) :
    (L-(a+d))+(L-(b-d))=(L-a)+(L-b) := by omega

theorem transferFeasible (L a b d : Int)
    (ha : 0 ≤ a) (hb : b ≤ L) (h1 : 0 ≤ d) (h2 : d ≤ b) (h3 : d ≤ L-a) :
    0 ≤ a+d ∧ a+d≤L ∧ 0≤b-d ∧ b-d≤L ∧ (a+d)+(b-d)=a+b := by
  omega

/-- Unqualified positions can contain up to U actual events. -/
theorem residualCount (M U h t : Nat) (hs : h+t≥M) (hu : t≤U) :
    M-U≤h := by omega

theorem residualCountAchievable (M U : Nat) : (M-U)+min M U=M := by omega
theorem noRoomForMisses (N K m : Nat) (h : N < K+m) :
    ¬ (K≤N∧m≤N-K) := by omega

def productSum (a b c : Nat) : Nat := (2-a)*(2-b)+(2-a)*(2-c)+(2-b)*(2-c)

theorem exhaustiveSmallN3L2B2 :
    ∀ a b c : Fin 3, a.val+b.val+c.val=2 →
      4≤productSum a.val b.val c.val := by decide

theorem compactAndSpreadExactly :
    productSum 2 0 0=4 ∧ productSum 1 1 0=5 := by decide

def cross (a b c : Nat) : Nat := (2-a)*(2-b)+(2-a)*(2-c)+(2-b)*(2-c)
theorem oddBudgetRemainder :
    (∀ a b c : Fin 3, a.val+b.val+c.val=3 → 2≤cross a.val b.val c.val)
    ∧ cross 2 1 0=2 := by decide

#print axioms transferProduct
#print axioms strictTransferProduct
#print axioms oneEventNumeratorInvariant
#print axioms transferFeasible
#print axioms residualCount
#print axioms residualCountAchievable
#print axioms noRoomForMisses
#print axioms exhaustiveSmallN3L2B2
#print axioms compactAndSpreadExactly
#print axioms oddBudgetRemainder
end SharedBlind
