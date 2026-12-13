import Result
namespace Bridge
open Rolling

variable {n b i : Nat}

def pack (u : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => 2*pack (fun i => u (i+1)) n + (u 0).toNat

theorem one_digit (x : Bool) : x.toNat≤1 := by cases x <;> decide

theorem pack_bound (n : Nat) (u : Nat → Bool) : pack u n<2^n := by
  induction n generalizing u with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have := ih (fun i => u (i+1))
    have := one_digit (u 0)
    rw [pack,Nat.pow_succ]
    omega

theorem pack_at (u : Nat → Bool) (e : i<n) : (pack u n).testBit i=u i := by
  induction n generalizing u i with
  | zero => omega
  | succ n ih =>
    rw [pack]
    have := one_digit (u 0)
    cases i with
    | zero =>
      rw [Nat.testBit_zero,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by omega)]
      cases u 0 <;> rfl
    | succ i =>
      rw [Nat.testBit_succ,show (2*pack (fun i => u (i+1)) n+(u 0).toNat)/2 =
          pack (fun i => u (i+1)) n by omega]
      exact ih _ (by omega)

theorem eq_bits {x y : Nat} (h : x<2^n) (k : y<2^n)
    (u : ∀ i, i<n → x.testBit i=y.testBit i) : x=y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases e : i<n
  · exact u i e
  · have t := Nat.pow_le_pow_right (by decide : 0<2) (by omega : n≤i)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h t),Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le k t)]

theorem pack_recovers (n : Nat) (u : Nat → Bool) {x : Nat}
    (h : x<2^n) (same : ∀ i, i<n → u i=x.testBit i) : pack u n=x :=
  eq_bits (pack_bound n u) h (fun _ l => (pack_at u l).trans (same _ l))

def encode (p : Reg b) := pack (bit p) b
def decode (b x : Nat) : Reg b := fun i => x.testBit i.val

theorem inverse (p : Reg b) : decode b (encode p)=p := by
  funext i
  simp [decode,encode,pack_at (bit p) i.isLt,bit,i.isLt]

end Bridge

#print axioms Bridge.one_digit
#print axioms Bridge.pack_bound
#print axioms Bridge.pack_at
#print axioms Bridge.eq_bits
#print axioms Bridge.pack_recovers
#print axioms Bridge.inverse
