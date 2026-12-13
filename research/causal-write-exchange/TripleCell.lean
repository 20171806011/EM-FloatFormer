import AdaptiveOctet
namespace Switching
open Rolling Bridge Beacon Window

variable {b k t i j a : Nat} {p q : Reg b}

def fresh (t : Nat) (p : Reg b) := ∀ i, 3*t≤i → bit p i=false

def store (t a : Nat) (p : Reg b) : Reg b :=
  fun i => if i.val<3*t then p i else a.testBit (i.val-3*t)

theorem init_fresh (t b : Nat) : fresh t (initial b) := by
  intro i _
  unfold bit
  split <;> rfl

theorem preserved (p : Reg b) (a : Nat) (l : i<3*t) :
    bit (store t a p) i=bit p i := by
  simp [bit,store,l]

theorem at_slot (p : Reg b) (a : Nat) (l : 3*(t+1)≤b) (v : j<3) :
    bit (store t a p) (3*t+j)=a.testBit j := by
  have q : 3*t+j<b := by omega
  have r : ¬3*t+j<3*t := by omega
  simp [bit,store,q,r]

theorem advance (t : Nat) (p : Reg b) (r : a<8) : fresh (t+1) (store t a p) := by
  intro i l
  have t1 : 3≤i-3*t := by omega
  have m : a<2^(i-3*t) :=
    Nat.lt_of_lt_of_le r (Nat.pow_le_pow_right (by decide :0<2) t1)
  have v : ¬i<3*t := by omega
  simp [bit,store,v,Nat.testBit_lt_two_pow m]

theorem const_dist (l : i≤j) (s : ∀ x, i≤x → x<j → bit p x=bit q x) :
    dist p q j=dist p q i := by
  induction j with
  | zero => rw [show i=0 by omega]
  | succ j ih =>
    by_cases u : i=j+1
    · rw [u]
    rw [dist_next,s j (by omega) (by omega),
      ih (by omega) (fun x a c => s x a (by omega))]
    simp

theorem add_slot {r : Reg b} (x : fresh t p) (y : fresh t r) (l : 3*(t+1)≤b)
    (v : a<8) : dist p (store t a r) b = dist p r b+pc a := by
  have q := advance t r v
  have e := const_dist (p:=p) (q:=store t a r) l
    (fun i a _ => (x i (by omega)).trans (q i a).symm)
  have f := const_dist (p:=p) (q:=r) (by omega : 3*t≤b)
    (fun i a _ => (x i a).trans (y i a).symm)
  have z : dist p (store t a r) (3*t)=dist p r (3*t) := by
    apply eq_sum
    intro i h
    rw [preserved _ _ h]
  have z0 : bit (store t a r) (3*t)=a.testBit 0 := at_slot r a l (by decide :0<3)
  rw [e,f,show 3*(t+1)=3*t+2+1 by omega,dist_next,dist_next,dist_next,z,
    x _ (by omega),x _ (by omega),x _ (by omega),
    at_slot r a l (by decide : 2<3),at_slot r a l (by decide :1<3),
    z0]
  unfold pc
  cases a.testBit 0 <;> cases a.testBit 1 <;> cases a.testBit 2 <;> simp

end Switching

#print axioms Switching.init_fresh
#print axioms Switching.preserved
#print axioms Switching.at_slot
#print axioms Switching.advance
#print axioms Switching.const_dist
#print axioms Switching.add_slot
