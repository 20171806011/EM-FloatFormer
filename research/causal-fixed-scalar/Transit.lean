import Cofinal
namespace Beacon
open Rolling

variable {A : Rule} {r k d i j t x y a : Nat}

def zeros (A : Rule) : Nat → Nat → Nat
  | 0, x => x
  | t+1, x => A (zeros A t x) 0

def through (A : Rule) (x : Nat) : Word → Nat
  | [] => x
  | a::w => A (through A x w) a

def Linear (d : Nat) (A : Rule) :=
  ∀ x y a, a<d → A x a ^^^ A y a=A (x ^^^ y) 0

def Period (A : Rule) (n : Nat) :=
  ∀ x, (zeros A n x).testBit 0=x.testBit 0

theorem zeros_right (A : Rule) (x n : Nat) : zeros A (n+1) x=zeros A n (A x 0) := by
  induction n with
  | zero => rfl
  | succ t ih => rw [zeros,ih];rfl

theorem add_zeros (A : Rule) (x t h : Nat) : zeros A (t+h) x=zeros A h (zeros A t x) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [←Nat.add_assoc,zeros,ih];rfl

theorem x_rotate (s : Fit r k d) {slot gap : Nat} (p : j<r) (e : slot+gap=k-1)
    (x : Nat) :
    (zeros (hx r k d) gap x).testBit ((k-1)*r+j) = x.testBit (slot*r+j)
    := by
    induction gap generalizing slot x with
    | zero => rw [show slot=k-1 by omega];rfl
    | succ gap ih =>
      have z := ih (slot:=slot+1) (by omega) (hx r k d x 0)
      rw [Nat.add_mul,Nat.one_mul,Nat.add_right_comm (slot*r)] at z
      have l := Nat.mul_le_mul_right r (show slot+1≤k-1 by omega)
      rw [Nat.add_mul,Nat.one_mul] at l
      rw [zeros_right,z,hi_at s _ (pos s.toSize) (by omega : slot*r+j<(k-1)*r)]

theorem x_cycle (s : Fit r k d) (p : j<r) (x : Nat) :
    (zeros (hx r k d) k x).testBit j=x.testBit (if j+1=r then 0 else j+1) := by
  have h := s.slots
  have z := x_rotate s (slot:=0) (gap:=k-1)
      (by split <;> omega : (if j+1=r then 0 else j+1)<r) (by omega) x
  rw [Nat.zero_mul,Nat.zero_add] at z
  have a := lo_at s (zeros (hx r k d) (k-1) x) (pos s.toSize) p
  have b : zeros (hx r k d) k x = hx r k d (zeros (hx r k d) (k-1) x) 0 := by
    exact (congrArg (fun t => zeros (hx r k d) t x) (show k=k-1+1 by omega))
  rw [b,a,z,Nat.zero_testBit,Bool.xor_false]

theorem x_full (s : Fit r k d) (p : j<r) (t x : Nat) :
    (zeros (hx r k d) (t*k) x).testBit j=x.testBit ((j+t)%r) := by
  induction t generalizing j with
  | zero => simp [zeros,Nat.mod_eq_of_lt p]
  | succ t ih =>
    rw [Nat.succ_mul,add_zeros,x_cycle s p,
      ih (j:=if j+1=r then 0 else j+1) (by split <;> omega)]
    by_cases e : j+1=r
    · rw [ite_eq_left e,Nat.zero_add,show j+t.succ=r+t by omega,Nat.add_mod_left]
    · rw [ite_eq_right e,show j+1+t=j+t.succ by omega]

theorem x_period (s : Fit r k d) : Period (hx r k d) (k*r) := by
  intro x
  have h := x_full s (by have := s.bits; omega : 0<r) r x
  rwa [Nat.mul_comm r k,Nat.zero_add,Nat.mod_self] at h

theorem y_period (s : Fit r k d) : Period (hy r k) (k*r) := by
  intro y
  have e (t : Nat) : zeros (hy r k) t y=spin (k*r) t y := by
    induction t with
    | zero => rfl
    | succ t ih => rw [zeros,hy,col_zero,Nat.xor_zero,spin,ih]
  rw [e,spin_at _ (npos s),Nat.zero_add,Nat.mod_self]

theorem x_linear (s : Fit r k d) : Linear d (hx r k d) := by
  intro x y a h
  have range (x i : Nat) (l : i<d) : hx r k d x i<2^(k*r) := by
    rw [←radix_exp s.toSize]
    exact (X_change s.toSize (mix_bound s _ l) _).1
  have p := pos s.toSize
  apply bounded_ext (Nat.xor_lt_two_pow (range x a h) (range y a h)) (range _ _ p)
  intro j e
  rw [Nat.testBit_xor]
  by_cases g : j<r
  · rw [lo_at s _ h g,lo_at s _ h g,lo_at s _ p g,Nat.testBit_xor,Nat.zero_testBit]
    generalize a.testBit j=z
    generalize x.testBit _=u
    generalize y.testBit _=v
    cases z <;> cases u <;> cases v <;> rfl
  · have eq : (k-1)*r+r=k*r := by rw [←Nat.succ_mul,show (k-1).succ=k by have := s.slots; omega]
    have l : j-r<(k-1)*r := by omega
    have f (x i : Nat) (u : i<d) : (hx r k d x i).testBit j=x.testBit (j-r) := by
      have z := hi_at s x u l
      rwa [show j-r+r=j by omega] at z
    rw [f x a h,f y a h,f _ 0 p,Nat.testBit_xor]

theorem y_linear (s : Fit r k d) : Linear d (hy r k) := by
  intro x y a _
  rw [hy,hy,hy,turn_linear (npos s),col_zero,Nat.xor_zero,
    Nat.xor_assoc,Nat.xor_comm (col (k*r) a),Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

theorem common_word (p : Linear d A) (x y : Nat) {w : Word} (h : Legal d w) :
    through A x w ^^^ through A y w=zeros A w.length (x ^^^ y) := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [through,through,p _ _ _ h.2,ih h.1,List.length_cons,zeros]

theorem common_zeros (pos : 0<d) (p : Linear d A) (x y t : Nat) :
    zeros A t x ^^^ zeros A t y=zeros A t (x ^^^ y) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [zeros,zeros,p _ _ _ pos,ih,zeros]

end Beacon

#print axioms Beacon.zeros_right
#print axioms Beacon.add_zeros
#print axioms Beacon.x_rotate
#print axioms Beacon.x_cycle
#print axioms Beacon.x_full
#print axioms Beacon.x_period
#print axioms Beacon.y_period
#print axioms Beacon.x_linear
#print axioms Beacon.y_linear
#print axioms Beacon.common_word
#print axioms Beacon.common_zeros
