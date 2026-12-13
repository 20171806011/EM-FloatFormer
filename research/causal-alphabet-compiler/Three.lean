import Digits
namespace Bridge
open Rolling Beacon

variable {k n i j a : Nat}

def unit (i : Nat) (b : Bool) := if b then 2^i else 0
def three (k a : Nat) := unit 0 (a.testBit 0) ^^^ unit k (a.testBit 1) ^^^ unit (2*k) (a.testBit 2)
def sites (k i : Nat) := i=0 ∨ i=k ∨ i=2*k

theorem unit_bound (h : i<n) (b : Bool) : unit i b<2^n := by
  unfold unit
  split
  · exact Nat.pow_lt_pow_right (by decide) h
  · exact Nat.two_pow_pos _

theorem unit_bit (i : Nat) (b : Bool) (j : Nat) :
    (unit i b).testBit j=(if j=i then b else false) := by
  unfold unit
  cases b <;> simp [Nat.testBit_two_pow,eq_comm]

theorem three_bit (k a i : Nat) :
    (three k a).testBit i =
      ((if i=0 then a.testBit 0 else false) ^^
       (if i=k then a.testBit 1 else false) ^^
       (if i=2*k then a.testBit 2 else false)) := by
  simp only [three,Nat.testBit_xor,unit_bit]

theorem three_zero (k : Nat) : three k 0=0 := by simp [three,unit]

theorem site_bit (p : 0<k) (l : j<3) (a : Nat) :
    (three k a).testBit (j*k)=a.testBit j := by
  rw [three_bit]
  have c : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases c with e|e|e <;> rw [e] <;> simp [show k≠0 by omega,show 2*k≠k by omega,
    show k≠2*k by omega,show 0≠k by omega,show 2*k≠0 by omega,show 0≠2*k by omega]

theorem three_spaced (p : 0<k) : Spaced 8 (3*k) k (three k) (sites k) := by
  refine ⟨by omega,p,?_,?_,?_,?_⟩
  · intro a _
    exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (unit_bound (by omega) _)
      (unit_bound (by omega) _)) (unit_bound (by omega) _)
  · intro i h; unfold sites at h;omega
  · intro i a j h _ u v
    unfold sites at h
    rw [three_bit,ite_eq_right (by omega : i+j≠0),ite_eq_right (by omega : i+j≠k),
      ite_eq_right (by omega : i+j≠2*k)]
    rfl
  · intro a b u v e
    apply eq_bits (n:=3) u v
    intro j l
    have g : sites k (j*k) := by
      unfold sites
      rcases (by omega : j=0 ∨ j=1 ∨ j=2) with z|z|z <;> simp [z]
    rw [←site_bit p l a,e _ g,site_bit p l]

theorem three_reaches (p : 0<k) : Reaches 8 (2^(3*k)) k (track (shift (3*k) (three k))) :=
  spaced_reach (three_spaced p) (by decide) (by rw [Nat.pow_mul])

theorem zero_padding {d : Nat} {g : Nat → Nat} (pd : 0<d) (z : g 0=0)
    {w : Word} (l : Legal d w) (h : w.length≤i) (n : Nat) :
    ∃ u : Word, Legal d u ∧ u.length=i ∧ track (shift n g) u=track (shift n g) w := by
  induction w generalizing i with
  | nil =>
    have init (t : Nat) : ∃ u : Word, Legal d u ∧ u.length=t ∧ track (shift n g) u=0 := by
      induction t with
      | zero => exact ⟨[],trivial,rfl,rfl⟩
      | succ t ih =>
        obtain ⟨w,a,b,c⟩ := ih
        exact ⟨0::w,⟨a,pd⟩,by simp [b],by rw [track,c,shift,turn_zero,z,Nat.xor_zero]⟩
    exact init i
  | cons a w ih =>
    rw [List.length_cons] at h
    obtain ⟨u,b,c,e⟩ := ih l.1 (by omega : w.length≤i-1)
    exact ⟨a::u,⟨b,l.2⟩,by rw [List.length_cons,c];omega,by rw [track,e,track]⟩

theorem three_late (p : 0<k) :
    Reaches 8 (2^(3*k)) (3*k) (track (shift (3*k) (three k))) := by
  intro x h
  obtain ⟨w,l,e,z⟩ := three_reaches p x h
  obtain ⟨u,c,j,f⟩ := zero_padding (by decide : 0<8) (three_zero k) l (by omega : w.length≤3*k) (3*k)
  exact ⟨u,c,j,f.trans z⟩

end Bridge

#print axioms Bridge.unit_bound
#print axioms Bridge.unit_bit
#print axioms Bridge.three_bit
#print axioms Bridge.three_zero
#print axioms Bridge.site_bit
#print axioms Bridge.three_spaced
#print axioms Bridge.three_reaches
#print axioms Bridge.zero_padding
#print axioms Bridge.three_late
