import BurstInject
namespace Switching
open Rolling Bridge Beacon Window

variable {k : Nat} {u : Word}

/-- A triangular bit transform followed, if appropriate, by complement. -/
def swap6 (x y : Bool) (a : Nat) := if x≠y ∧ a%2=1 then a ^^^ 6 else a
def perm (x y : Bool) (a : Nat) := swap6 x y a ^^^ (if x then 0 else 7)
def unperm (x y : Bool) (a : Nat) := swap6 x y (a ^^^ (if x then 0 else 7))
def pc (z : Nat) := (z.testBit 0).toNat + (z.testBit 1).toNat + (z.testBit 2).toNat
def write3 (k : Nat) (w : Word) (a : Nat) :=
  perm ((track (hard k) w).testBit 0) ((track (easy k) w).testBit 0) a
def tariff (k : Nat) (w : Word) (a : Nat) := pc (write3 k w a)
def fee (k : Nat) : Word → Nat
  | [] => 0
  | a::w => fee k w + tariff k w a

def expWeight (n t : Nat) := 9^t*8^(3*n-t)

theorem tables : ∀ x y : Bool, ∀ a : Fin 8,
    perm x y a.val<8 ∧ unperm x y (perm x y a.val)=a.val := by decide +kernel

theorem three_in (k : Nat) (w : Word) {i : Nat} (s : i<8) : write3 k w i<8 :=
  (tables _ _ ⟨i,s⟩).1

theorem distinct3 (k : Nat) (w : Word) {i j : Nat} (s : i<8) (r : j<8)
    (q : write3 k w i=write3 k w j) : i=j := by
  let x := (track (hard k) w).testBit 0
  let y := (track (easy k) w).testBit 0
  exact (tables x y ⟨i,s⟩).2.symm.trans
    ((congrArg (unperm x y) q).trans (tables x y ⟨j,r⟩).2)

theorem tariff_cap (k : Nat) (w : Word) (a : Nat) : tariff k w a≤3 := by
  unfold tariff pc
  cases (write3 k w a).testBit 0 <;> cases (write3 k w a).testBit 1 <;>
    cases (write3 k w a).testBit 2 <;> decide

theorem fee_cap (k : Nat) (w : Word) : fee k w≤3*w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons i w ih =>
    rw [fee,List.length_cons]
    have t := tariff_cap k w i
    omega

theorem moments (x y : Bool) :
    total 8 (fun i => units x y i*pc (perm x y i)) ≤ 136 ∧
    total 8 (fun i => units x y i*expWeight 1 (pc (perm x y i))) ≤ 58395 := by
  cases x <;> cases y <;> decide +kernel

end Switching

#print axioms Switching.tables
#print axioms Switching.three_in
#print axioms Switching.distinct3
#print axioms Switching.tariff_cap
#print axioms Switching.fee_cap
#print axioms Switching.moments
