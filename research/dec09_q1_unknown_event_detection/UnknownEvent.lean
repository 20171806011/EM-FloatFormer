import Std
set_option autoImplicit false

namespace UnknownEvent

def rising (r : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => rising r k * (r+k)

theorem risingDenomControlsDimension (r k : Nat) :
    r^k ≤ rising r k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    simp only [Nat.pow_succ, rising]
    exact Nat.le_trans (Nat.mul_le_mul_right r ih)
      (Nat.mul_le_mul_left (rising r k) (by omega))

theorem risingDenomStep (r k : Nat) :
    rising (r+1) k * r = rising r k * (r+k) := by
  induction k with
  | zero => simp [rising]
  | succ k ih =>
    simp only [rising]
    rw [show r+1+k = r+(k+1) by omega]
    rw [Nat.mul_right_comm (rising (r+1) k), ih]

theorem productWeightOrder (u v r : Nat) (h : u≤v) :
    u^r ≤ v^r := by
  induction r with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    simp only [Nat.pow_succ]
    exact Nat.mul_le_mul ih h

theorem oneReferenceTruncCdfFactor
    (u scale : Nat) (r k : Nat) :
    u^(r+k) * scale^r = (u^r * scale^r)*u^k := by
  rw [Nat.pow_add, Nat.mul_right_comm]

theorem betaOneFiniteMixtureFactor (ks : List Nat) (w : Nat → Nat) (u r : Nat) :
    (ks.map (fun k => w k*u^(r+k))).sum =
      u^r * (ks.map (fun k => w k*u^k)).sum := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    rw [ih,Nat.pow_add,Nat.mul_left_comm (w k)]

theorem marginalBudgetAtLeastOneSmall
    (A : List Nat) (b : Nat) (h : A.sum < (b+1)*A.length) :
    ∃ x∈A, x≤b := by
  induction A with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hb : x≤b
    · exact ⟨x,by simp,hb⟩
    · have h2 : xs.sum < (b+1)*xs.length := by
        simp [List.sum_cons, Nat.mul_add] at h
        omega
      obtain ⟨t,ht,hsmall⟩ := ih h2
      exact ⟨t,by simp [ht],hsmall⟩

theorem equalSlotMassSurvival (den a i : Int) :
    (den-i*a)-a = den-(i+1)*a := by
  rw [Int.add_mul]
  omega

theorem greedySurvivalDominance (s s' c c' : Int) (hs : s'≤s) (hc : c≤c') :
    s'-c'≤s-c := by omega

theorem noReferenceChanceBound
    (α p : Nat) (v : List Nat) (h : v.sum≤α) (hall : ∀ x∈v, p≤x) :
    p*v.length≤α := by
  apply Nat.le_trans ?_ h
  clear h
  induction v with
  | nil => simp
  | cons x xs ih =>
    have hx := hall x (by simp)
    have hxs := ih (by
      intro z hz
      exact hall z (by simp [hz]))
    simp [List.sum_cons, Nat.mul_add]
    omega

theorem positiveMomentPartialSumMonotone
    (vals weights : List Nat) (r : Nat) (x y : Nat) (hxy : x≤y) :
    (vals.map (fun i => (weights[i]?.getD 0)*(x^i*r))).sum ≤
    (vals.map (fun i => (weights[i]?.getD 0)*(y^i*r))).sum := by
  induction vals with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (productWeightOrder x y i hxy))) ih

#print axioms risingDenomControlsDimension
#print axioms risingDenomStep
#print axioms productWeightOrder
#print axioms oneReferenceTruncCdfFactor
#print axioms betaOneFiniteMixtureFactor
#print axioms marginalBudgetAtLeastOneSmall
#print axioms equalSlotMassSurvival
#print axioms greedySurvivalDominance
#print axioms noReferenceChanceBound
#print axioms positiveMomentPartialSumMonotone

end UnknownEvent
