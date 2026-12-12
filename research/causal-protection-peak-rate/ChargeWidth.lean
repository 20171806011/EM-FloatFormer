import WholeFan
namespace Reveal
open Finset
open scoped Classical
variable {J X O : Type} [Fintype J] [DecidableEq J] [Fintype O]
variable {S : Book J} {P : Process S X O} {s k r t T c m A : ℕ}
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {q : X → ℕ → J → K}

theorem charge_width (wide : 2≤Fintype.card O) (ok : SoftOn P (flatSupply 1) T q)
    (stop : s+r=T) (x : X) :
    (Fintype.card O+1)*width (cell P x s)≤
      treeBill (Fintype.card O) (flatSupply 1) s r + r := by
  obtain ⟨v,h,budget⟩ := whole_fan wide ok stop x
  let fee := fun j => v j+loss (q x s j) (P.goal x j)
  have bound (j : J) : |q x s j|≤1 := abs_le.mpr (ok.within x s (by omega) j)
  have lo : (∑ _j∈pending P x s,((Fintype.card O:K)+1))≤∑ j∈pending P x s,fee j := by
    apply sum_le_sum
    intro j m
    obtain ⟨b,g⟩ := costly_sign (q x s j)
    obtain ⟨y,e,d⟩ := both_signs m b
    have bad : 1≤|q x s j-target (P.goal y) j| := by
      rw [target,d,terminal_distance _ (bound j),g]
      exact le_add_of_nonneg_right (abs_nonneg _)
    have a := h.adverse y e j bad
    unfold fee
    linarith [cheap_sign (q x s j) (P.goal x j)]
  have pos (j : J) : 0≤fee j := by
    have a := (abs_nonneg _).trans (h.travel x (fun _ _ => rfl) j)
    exact add_nonneg a ((sub_nonneg.mpr (bound j)).trans (cheap_sign _ _))
  have mid := sum_le_sum_of_subset_of_nonneg (f:=fee) (subset_univ (pending P x s))
    (fun j _ _ => pos j)
  have travel : cost (q x s) (P.goal x)≤(r:K) := by
    simpa only [flatSupply,one_mul,show T-s=r by omega] using
      soft_future ok x (show s≤T by omega)
  have g := lo.trans mid
  rw [show (∑ j,fee j)=(∑ j,v j)+cost (q x s) (P.goal x) by unfold fee cost; rw [sum_add_distrib]] at g
  have z := g.trans (add_le_add budget travel)
  rw [sum_const,nsmul_eq_mul,pending_size,mul_comm] at z
  exact_mod_cast z

theorem same_unit_bill (A r s t : ℕ) :
    treeBill A (flatSupply 1) s r=treeBill A (flatSupply 1) t r := by
  induction r generalizing s t with
  | zero => simp [treeBill]
  | succ r ih =>
    rw [treeBill,treeBill,flat_slots,flat_slots,ih (s+1) (t+1)]

theorem extra_layer (A r s : ℕ) :
    treeBill A (flatSupply 1) s (r+1)=treeBill A (flatSupply 1) s r+A^(r+1) := by
  rw [treeBill,flat_slots,same_unit_bill A r (s+1) s,Nat.mul_add,Nat.mul_one,Nat.add_comm]
  exact flat_bill A s r

theorem paired_bill {i : ℕ} (A s : ℕ) (cap : 2*i≤r) :
    (A+1)*pairCount A r i + treeBill A (flatSupply 1) s (r-2*i)=
      treeBill A (flatSupply 1) s r := by
  induction i with
  | zero => simp [pairCount]
  | succ i ih =>
    let n := r-2*(i+1)
    rw [←ih (by omega),pairCount,
      show r-(2*i+1)=n+1 by unfold n;omega,
      show r-2*i=n+1+1 by unfold n;omega,extra_layer,extra_layer,pow_succ A (n+1)]
    unfold n
    ring

theorem exhausted_bill (A s r : ℕ) :
    treeBill A (flatSupply 1) s r=
      (A+1)*pairCount A r (r/2)+A*(r%2) := by
  rw [←paired_bill (r:=r) (i:=r/2) A s (by omega),
    show r-2*(r/2)=r%2 by omega]
  have split : r%2=0 ∨ r%2=1 := by omega
  rcases split with e|e <;> simp [e,treeBill,flat_slots]

#print axioms charge_width
#print axioms same_unit_bill
#print axioms extra_layer
#print axioms paired_bill
#print axioms exhausted_bill
end Reveal
