import Peeling
namespace Reveal
open Finset
variable {b q i j : ℕ}

structure First (b q i : ℕ) : Prop where
  pos : 1≤i
  fit : b*i+1≤q^i
  past : ∀ j, 1≤j → j<i → q^j≤b*j

def spanLimit (b q i : ℕ) := if q≤b then b*i+1 else b+2

theorem first_unique (a : First b q i) (c : First b q j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · have low := a.fit
    have top := c.past i a.pos h
    omega
  · exact h
  have low := c.fit
  have top := a.past j c.pos h
  omega

theorem power_grows (letters : 2≤q) (large : 4≤i) : i*i≤q^i := by
  induction i,large using Nat.le_induction with
  | base =>
    have t := Nat.pow_le_pow_left letters 4
    exact le_trans (by decide : 4*4≤2^4) t
  | succ n ge ih =>
    have u := Nat.mul_le_mul_right n ge
    have v := Nat.mul_le_mul_left (q^n) letters
    rw [Nat.succ_mul,Nat.mul_succ,pow_succ]
    omega

theorem first_exists (batch : 2≤b) (letters : 2≤q) :
    ∃ i, First b q i ∧ i≤2*b+1 := by
  let p := fun i => 1≤i ∧ b*i+1≤q^i
  have start : p (2*b+1) := by
    have g := power_grows (i:=2*b+1) letters (by omega)
    have less := Nat.mul_lt_mul_of_pos_right (show b<2*b+1 by omega)
      (show 0<2*b+1 by omega)
    exact ⟨by omega,by omega⟩
  have live : ∃ i, p i := ⟨_,start⟩
  have at_min := Nat.find_spec live
  refine ⟨Nat.find live,⟨at_min.1,at_min.2,?_⟩,Nat.find_min' live start⟩
  intro j pos lt
  by_contra! bad
  exact Nat.find_min live lt ⟨pos,bad⟩

theorem first_long (small : q≤b) (f : First b q i) :
    ∃ h, i=h+1 ∧ 1≤h := by
  have g := f.pos
  have h := f.fit
  refine ⟨i-1,by omega,?_⟩
  by_contra! no
  rw [show i=1 by omega,pow_one,Nat.mul_one] at h
  omega

theorem first_short (large : b<q) (f : First b q i) : i=1 := by
  have g := f.pos
  by_contra! no
  have top := f.past 1 (by decide) (by omega)
  rw [pow_one,Nat.mul_one] at top
  omega

#print axioms first_unique
#print axioms power_grows
#print axioms first_exists
#print axioms first_long
#print axioms first_short
end Reveal
