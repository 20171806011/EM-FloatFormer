import Rows
namespace Bridge
open Rolling Beacon

variable {x y n m : Nat}

def pent (n x : Nat) := x ^^^ (spin n 1 x ^^^ (spin n 2 x ^^^ (spin n 3 x ^^^ spin n 4 x)))

theorem pent_zero (n : Nat) : pent n 0=0 := by simp [pent,spin_zero]

theorem pent_bound (p : 0<n) (h : x<2^n) : pent n x<2^n :=
  Nat.xor_lt_two_pow h (Nat.xor_lt_two_pow (spin_bounded p h _)
    (Nat.xor_lt_two_pow (spin_bounded p h _)
      (Nat.xor_lt_two_pow (spin_bounded p h _) (spin_bounded p h _))))

theorem pent_linear (p : 0<n) (x y : Nat) :
    pent n (x ^^^ y)=pent n x ^^^ pent n y := by
  simp only [pent,spin_linear p]
  ac_rfl

theorem pent_turn (p : 0<n) (x : Nat) : pent n (turn n x)=turn n (pent n x) := by
  simp only [pent,←spin_right,turn_linear p];rfl

theorem telescope (p : 0<n) (x : Nat) :
    pent n x ^^^ turn n (pent n x) = x ^^^ spin n 5 x := by
  have m : pent n x=(x ^^^ (spin n 1 x ^^^ spin n 2 x ^^^ spin n 3 x ^^^ spin n 4 x)) := by
    simp only [pent,Nat.xor_assoc]
  have r : turn n (pent n x)=(spin n 1 x ^^^ spin n 2 x ^^^ spin n 3 x ^^^ spin n 4 x) ^^^ spin n 5 x := by
    simp only [pent,turn_linear p,Nat.xor_assoc];rfl
  rw [r,m,Nat.xor_assoc,xor_cancel]

theorem fixed_five (p : 0<n) (e : n=3*(5*m+4)) (h : x<2^n) (u : spin n 5 x=x) :
    turn n x=x := by
  have r (t : Nat) : spin n (5*t) x=x := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Nat.mul_succ,←compose,ih,u]
  have z := r (6*m+5)
  rw [show 5*(6*m+5)=n+n+1 by omega,spin,←compose,spin_full h p,spin_full h p] at z
  exact z

theorem pent_null (p : 0<n) (e : n=3*(5*m+4)) (h : x<2^n) (u : pent n x=0) : x=0 := by
  have z := telescope p x
  rw [u,turn_zero,Nat.zero_xor] at z
  have l : spin n 5 x=x := by rw [←xor_cancel x (spin n 5 x),←z,Nat.xor_zero]
  have q := fixed_five p e h l
  have r (t : Nat) : spin n t x=x := by
    induction t with
    | zero => rfl
    | succ t ih => rw [spin,ih,q]
  simpa only [pent,r,Nat.xor_self,Nat.xor_zero] using u

theorem pent_inj (p : 0<n) (e : n=3*(5*m+4)) (h : x<2^n) (l : y<2^n)
    (u : pent n x=pent n y) : x=y := by
  have z := pent_null p e (Nat.xor_lt_two_pow h l) (by rw [pent_linear p,u,Nat.xor_self])
  rw [←xor_cancel y x,Nat.xor_comm y x,z,Nat.xor_zero]

theorem pent_surj (p : 0<n) (e : n=3*(5*m+4)) (h : x<2^n) :
    ∃ y, y<2^n ∧ pent n y=x := by
  apply all_marks _ h
  exact ⟨fun _ u => pent_bound p u,fun _ _ a t b =>
    Nat.ne_of_lt a (pent_inj p e (Nat.lt_trans a t) t b)⟩

end Bridge

#print axioms Bridge.pent_zero
#print axioms Bridge.pent_bound
#print axioms Bridge.pent_linear
#print axioms Bridge.pent_turn
#print axioms Bridge.telescope
#print axioms Bridge.fixed_five
#print axioms Bridge.pent_null
#print axioms Bridge.pent_inj
#print axioms Bridge.pent_surj
