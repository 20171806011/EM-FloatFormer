import Pricing
namespace Flush
open Finset
open scoped Classical

variable {L : Type} [DecidableEq L] {U Q : Finset L} {m M : ℕ}

/-- The constant term is exact, including the three-lights boundary. -/
theorem center_price (size : U.card=2*m) (large : 3≤m) :
    price (U.powersetCard m) 2=m+3 := by
  let r := m-1
  have e : r+1=m := by unfold r; omega
  have lo : r*2≤U.card := by omega
  have hi : U.card≤r*(2+1) := by omega
  obtain ⟨F,g,a⟩ := balanced lo hi
  rw [e] at g
  rw [show Nat.choose (2+1) 2=3 by decide] at a
  apply Nat.le_antisymm
  · exact (minimal g).trans (by omega)
  apply lower (slice U m) (by omega)
  intro G h
  rw [←e] at h
  have b := pair_lower h 2
  rw [show Nat.choose (2+1) 2=3 by decide] at b
  omega

theorem center_exact (size : U.card=2*m) (large : 3≤m) :
    Feasible (U.powersetCard m) ∅ (m-2) 2 M ↔ m+3≤M := by
  have ok : m≤U.card := by omega
  rw [exact (slice U m) (powersetCard_nonempty.mpr ok),no_question,
    show m-(m-2)=2 by omega,center_price size large,and_iff_right le_rfl]

theorem central_power (m : ℕ) : 2^m≤Nat.choose (2*m) m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h := Nat.choose_le_choose m (show 2*m≤2*m+1 by omega)
    have e := Nat.choose_symm (show m≤2*m+1 by omega)
    rw [show 2*m+1-m=m+1 by omega] at e
    rw [show 2*(m+1)=(2*m+1).succ by omega,Nat.choose_succ_succ,
        show m.succ=m+1 by rfl,e,Nat.pow_succ]
    omega

theorem late_lower (size : U.card=2*m)
    (ok : Feasible (U.powersetCard m) Q 0 m M) : 2^m≤M := by
  have g := ((all_late_any (by omega : m≤U.card)).mp ok).2
  rw [size] at g
  exact (central_power m).trans g

#print axioms center_price
#print axioms center_exact
#print axioms central_power
#print axioms late_lower
end Flush
