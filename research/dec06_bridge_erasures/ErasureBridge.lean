import Std
namespace ErasureBridge

def parity (a b : Bool) : Bool := xor a b

theorem xorKnownLeft (a b c : Bool) (h : parity a b = parity a c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all [parity]

theorem xorRecover (a b : Bool) : parity a (parity a b) = b := by
  cases a <;> cases b <;> decide

def observe {I : Type} (erase : I → Bool) (x : I → Bool) (i : I) : Option Bool :=
  if erase i then none else some (x i)

theorem sameTranscript {I : Type} (erase : I → Bool) (x y : I → Bool)
    (h : ∀ i, erase i = false → x i = y i) : observe erase x = observe erase y := by
  funext i
  cases hi : erase i <;> simp [observe, hi, h i]

theorem starLeafForced {I : Type} (erase : I → Bool) (x y : I → Bool) (j : I)
    (anchor : Bool) (decoder : (I → Option Bool) → Bool)
    (h : ∀ i, erase i = false → x i = y i)
    (hx : decoder (observe erase x) = parity anchor (x j))
    (hy : decoder (observe erase y) = parity anchor (y j)) :
    x j = y j := by
  rw [sameTranscript erase x y h] at hx
  exact xorKnownLeft _ _ _ (hx.symm.trans hy)

theorem mergeTwoRadiusOne {I : Type} [DecidableEq I] (x y z : I → Bool) (a b : I)
    (hx : ∀ i, i ≠ a → x i = z i)
    (hy : ∀ i, i ≠ b → y i = z i) :
    observe (fun i => decide (i = a ∨ i = b)) x =
    observe (fun i => decide (i = a ∨ i = b)) y := by
  apply sameTranscript
  intro i no
  have hn : ¬ (i = a ∨ i = b) := by simpa using no
  exact (hx i (fun e => hn (.inl e))).trans (hy i (fun e => hn (.inr e))).symm

theorem divertedLeavesFactor (d t : Nat) : d + t + 1 ≤ 2^d * (t+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^d) 2, Nat.mul_assoc, Nat.two_mul]
    omega

theorem twoColumnPatterns {w : Nat} (p q : BitVec w)
    (hp : p ≠ 0#w) (hq : q ≠ 0#w) (hpq : p ≠ q) :
    ∀ a b c d : Bool,
    ((if a then p else 0#w) ^^^ (if b then q else 0#w)) =
    ((if c then p else 0#w) ^^^ (if d then q else 0#w)) → (a,b) = (c,d) := by
  intro a b c d h
  cases a <;> cases b <;> cases c <;> cases d <;>
     simp only [Bool.false_eq_true, if_false, if_true, BitVec.zero_xor, BitVec.xor_zero] at h <;> first
       | rfl
       | exact (hp h).elim
       | exact (hp h.symm).elim
       | exact (hq h).elim
       | exact (hq h.symm).elim
       | exact (hpq h).elim
       | exact (hpq h.symm).elim
       | exact (hpq (BitVec.xor_eq_zero_iff.mp h)).elim
       | exact (hpq (BitVec.xor_eq_zero_iff.mp h.symm)).elim
       | exact (hq (BitVec.xor_right_inj p |>.mp
                     (h.trans (BitVec.xor_zero (x := p)).symm))).elim
       | exact (hq (BitVec.xor_right_inj p |>.mp
                     (h.symm.trans (BitVec.xor_zero (x := p)).symm))).elim
       | exact (hp (BitVec.xor_left_inj q |>.mp
                     (h.trans (BitVec.zero_xor (x := q)).symm))).elim
       | exact (hp (BitVec.xor_left_inj q |>.mp
                     (h.symm.trans (BitVec.zero_xor (x := q)).symm))).elim

#print axioms xorRecover
#print axioms sameTranscript
#print axioms starLeafForced
#print axioms mergeTwoRadiusOne
#print axioms divertedLeavesFactor
#print axioms twoColumnPatterns
end ErasureBridge
