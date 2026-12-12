import Scale
import Signatures
namespace Flush
open Finset
open scoped Classical

variable {L : Type} [DecidableEq L] {U Q : Finset L} {m q M : ℕ}

theorem narrow (room : m≤U.card) (cap : U.card≤2*(m-1)) (pos : 2≤m) :
    price (U.powersetCard m) 2=U.card-m+1 := by
  let r := m-1
  have e : r+1=m := by unfold r;omega
  obtain ⟨F,g,a⟩ := balanced (by omega : r*1≤U.card) (by omega)
  rw [e] at g
  rw [show Nat.choose (1+1) 2=1 by decide] at a
  apply Nat.le_antisymm
  · exact (minimal g).trans (by omega)
  apply lower (slice U m) pos
  intro G h
  rw [←e] at h
  have b := pair_lower h 1
  rw [show Nat.choose (1+1) 2=1 by decide] at b
  omega

theorem powers (q : ℕ) : (∑ i∈range (q+1), q.choose i)=2^q := by
  have e := collect_sizes (range q) (fun _ => 1)
  simpa [card_powerset] using e.symm

theorem middle_term (n : U.card=2*m-q) (lo : 2≤q) (hi : q≤m) {i : ℕ} (h : i≤q) :
    (if i≤m then price (U.powersetCard (m-i)) (2-i) else 0)=
       1+(if 0=i then m-q else 0)+(if 1=i then m-q+1 else 0) := by
  rw [ite_eq_left (h.trans hi)]
  rcases i with _|_|i
  · rw [Nat.sub_zero,Nat.sub_zero,narrow (by omega) (by omega) (by omega)]
    simp [n]
    omega
  · rw [show 2-1=1 by decide,one_exact (by omega) (by omega)]
    simp [n]
    omega
  rw [show 2-i.succ.succ=0 by omega,
    no_debt (slice _ _) (powersetCard_nonempty.mpr (by omega))]
  simp

theorem middle_price (size : U.card=2*m) (sub : Q⊆U) (lo : 2≤Q.card) (hi : Q.card≤m) :
    cost (U.powersetCard m) Q 2=2^Q.card+(m-Q.card)+Q.card*(m-Q.card+1) := by
  have n : (U \ Q).card=2*m-Q.card := by rw [card_sdiff_of_subset sub,size]
  rw [signature_sum sub (by omega)]
  let q := Q.card
  let f := fun i => 1+(if 0=i then m-q else 0)+(if 1=i then m-q+1 else 0)
  have e : (∑ i∈range (q+1),q.choose i*
      (if i≤m then price ((U \ Q).powersetCard (m-i)) (2-i) else 0)) =
      ∑ i∈range (q+1),q.choose i*f i := by
    apply sum_congr rfl
    intro i h
    exact congrArg (q.choose i * ·) (middle_term n lo hi (Nat.le_of_lt_succ (mem_range.mp h)))
  rw [e]
  unfold f
  simp only [Nat.mul_add,Nat.mul_one,mul_ite,Nat.mul_zero,sum_add_distrib,
    powers,sum_ite_eq,mem_range,Nat.zero_lt_succ,ite_true,Nat.choose_zero_right,
    Nat.one_mul,Nat.choose_one_right]
  rw [ite_eq_left (by unfold q;omega : 1<q+1)]

theorem middle_exact (size : U.card=2*m) (sub : Q⊆U) (lo : 2≤Q.card) (hi : Q.card≤m) :
    Feasible (U.powersetCard m) Q (m-2) 2 M ↔
      2^Q.card+(m-Q.card)+Q.card*(m-Q.card+1)≤M := by
  rw [exact (slice U m) (powersetCard_nonempty.mpr (by omega)),
    show m-(m-2)=2 by omega,middle_price size sub lo hi,and_iff_right le_rfl]

theorem one_less (size : U.card=2*m-1) (pos : 2≤m) :
    price (U.powersetCard m) 2=m+1 := by
  let r := m-1
  have e : r+1=m := by unfold r;omega
  obtain ⟨F,g,a⟩ := balanced (by omega : r*2≤U.card) (by omega)
  rw [e] at g
  rw [show Nat.choose (2+1) 2=3 by decide] at a
  apply Nat.le_antisymm
  · exact (minimal g).trans (by omega)
  apply lower (slice U m) pos
  intro G h
  rw [←e] at h
  have b := pair_lower h 2
  rw [show Nat.choose (2+1) 2=3 by decide] at b
  omega

theorem one_question (size : U.card=2*m) (sub : Q⊆U) (one : Q.card=1) (pos : 2≤m) :
    cost (U.powersetCard m) Q 2=2*m+2 := by
  have n : (U \ Q).card=2*m-1 := by rw [card_sdiff_of_subset sub,size,one]
  rw [signature_sum sub pos,one,sum_range_succ,sum_range_one,
    ite_eq_left (by omega : 0≤m),ite_eq_left (by omega : 1≤m),Nat.sub_zero,Nat.sub_zero,
    one_less n pos,show 2-1=1 by decide,one_exact (by omega) (by omega)]
  simp only [Nat.choose_zero_right,Nat.choose_one_right,Nat.one_mul]
  omega

theorem many_questions (size : U.card=2*m) (sub : Q⊆U) (pos : 2≤m) :
    cost (U.powersetCard m) Q 2=(patterns (U.powersetCard m) Q).card ↔ m+1≤Q.card := by
  have e := absorb_iff (s:=m) (r:=m-2) sub (by omega)
  rw [show m-(m-2)=2 by omega] at e
  rw [e]
  omega

#print axioms narrow
#print axioms powers
#print axioms middle_term
#print axioms middle_price
#print axioms middle_exact
#print axioms one_less
#print axioms one_question
#print axioms many_questions
end Flush
