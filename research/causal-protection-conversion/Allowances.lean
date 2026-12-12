import Peak
namespace Reveal
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p r d : ℕ} {a : K}

def physicalNeed (p r : ℕ) := r+(if 2≤r then p-2 else 0)
def fractionNeed (p r : ℕ) := r+(if 2≤r then p-(if p<r then 1 else 2) else 0)

theorem enough_future (extra : r<d) (pos : 0<a) (cap : a≤1)
    (crowd : (d:K)+2*a≤r+(d:K)*a) : 2≤r := by
  have wide : (2:K)≤d := by
    by_contra! small
    have g : (r:K)<d := Nat.cast_lt.mpr extra
    have u := mul_le_mul_of_nonneg_right small.le pos.le
    linarith
  have q := mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr wide)
  have n : (2:K)≤r := by linarith
  exact_mod_cast n

theorem one_saved (extra : r<d) (pos : 0<a) (cap : a≤1)
    (load : (d:K)+2*a≤r+(p:K)) (crowd : (d:K)+2*a≤r+(d:K)*a) :
    d+1≤r+p ∧ (d+2≤r+p ∨ p<r) := by
  have minr := enough_future extra pos cap crowd
  have strict : (d:K)<((r+p:ℕ):K) := by rw [Nat.cast_add];linarith
  rw [Nat.cast_lt] at strict
  refine ⟨by omega,or_iff_not_imp_left.mpr ?_⟩
  intro no
  have near : r+p=d+1 := by omega
  have n : (r:K)+p=d+1 := by exact_mod_cast near
  have big : (2:K)≤d := by exact_mod_cast (show 2≤d by omega)
  have half : 2*a≤1 := by linarith
  have g := mul_le_mul_of_nonneg_left half (sub_nonneg.mpr big)
  have q : (p:K)<r := by linarith
  exact Nat.cast_lt.mp q

variable {J : Type} [Fintype J] [DecidableEq J] {A : Finset J} {z : J → K}

theorem hard_allowance (h : Cut A z p r) (states : three z) : A.card≤physicalNeed p r := by
  unfold physicalNeed
  by_cases extra : r<A.card
  · obtain ⟨j,_,pos,cap,load,crowd⟩ := peak_structure h extra
    have low := enough_future extra pos cap crowd
    have e : |z j|=1 := by
      rcases states j with a|a|a <;> rw [a] at pos ⊢ <;> simp_all
    have bill : (A.card:K)+2≤(r:K)+p := by linarith
    have g : A.card+2≤r+p := by exact_mod_cast bill
    rw [ite_eq_left low]
    omega
  omega

theorem soft_allowance (h : Cut A z p r) : A.card≤fractionNeed p r := by
  unfold fractionNeed
  by_cases extra : r<A.card
  · obtain ⟨j,_,pos,cap,load,crowd⟩ := peak_structure h extra
    have low := enough_future extra pos cap crowd
    have g := one_saved extra pos cap load crowd
    split_ifs <;> omega
  omega

theorem soft_dominates (p r : ℕ) : physicalNeed p r≤fractionNeed p r := by
  unfold physicalNeed fractionNeed
  split_ifs <;> omega

#print axioms enough_future
#print axioms one_saved
#print axioms hard_allowance
#print axioms soft_allowance
#print axioms soft_dominates
end Reveal
