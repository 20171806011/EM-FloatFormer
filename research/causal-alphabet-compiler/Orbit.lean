import Sandwich
import FiniteCase
namespace Bridge
open Rolling Beacon

variable {n d i b k t : Nat} {g f : Nat → Nat}

def shift (n : Nat) (g : Nat → Nat) : Rule := fun x a => turn n x ^^^ g a

def Columns (d n : Nat) (g : Nat → Nat) := ∀ i, i<d → g i<2^n

theorem compose (n t u x : Nat) : spin n t (spin n u x)=spin n (u+t) x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [spin,ih,←Nat.add_assoc,spin]

theorem spin_mod (p : 0<n) {x : Nat} (l : x<2^n) (t : Nat) :
    spin n t x=spin n (t%n) x := by
  apply eq_bits (spin_bounded p l _) (spin_bounded p l _)
  intro i h
  rw [spin_at _ h,spin_at _ h,Nat.add_mod_mod]

theorem spin_injective (p : 0<n) {x y : Nat} (u : x<2^n) (v : y<2^n)
    (h : turn n x=turn n y) : x=y := by
  have e := congrArg (spin n (n-1)) h
  rwa [←spin_right,←spin_right,show n-1+1=n by omega,spin_full u p,spin_full v p] at e

theorem legal_shift (p : 0<n) (c : Columns d n g) {w : Word} (l : Legal d w) :
    track (shift n g) w<2^n := by
  cases w with
  | nil => exact Nat.two_pow_pos _
  | cons a w => exact Nat.xor_lt_two_pow (turn_bounded p _) (c _ l.2)

theorem shift_scan (d n : Nat) (g : Nat → Nat) : Scans d (shift n g) n := by
  have seen (i : Nat) (l : i<n) : Seen d (shift n g) (i+1) i := by
    induction i with
    | zero => exact low_seen _ _
    | succ i ih =>
      intro x y e
      obtain ⟨_,a,_,c⟩ := e
      have z := ih (by omega) _ _ c
      have h : i<n := by omega
      rw [shift,shift,Nat.testBit_xor,Nat.testBit_xor,turn_at _ h,turn_at _ h,
        ite_eq_right (show i+1≠n by omega)] at z
      exact undo_xor z
  exact fun _ _ u v e => eq_bits u v fun i h => earlier (seen i h) h _ _ e

theorem shift_period (p : 0<n) (e : g 0=0) : Period (shift n g) n := by
  intro x
  have h (t : Nat) : zeros (shift n g) t x=spin n t x := by
    induction t with
    | zero => rfl
    | succ t ih => rw [zeros,shift,e,Nat.xor_zero,ih,spin]
  rw [h,spin_at _ p,Nat.zero_add,Nat.mod_self]

theorem shift_linear (d : Nat) (p : 0<n) (e : g 0=0) : Linear d (shift n g) := by
  intro x y a _
  rw [shift,shift,shift,turn_linear p,e,Nat.xor_zero,Nat.xor_assoc,
    Nat.xor_comm (g a),Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

theorem metric (dd : 0<d) (p : 0<n) (u : g 0=0) (v : f 0=0) :
    Twin d n (shift n g) (shift n f) := by
  refine ⟨code_full dd (shift_scan _ _ _),code_full dd (shift_scan _ _ _),?_⟩
  exact fun x y a b e q _ _ h l w => pairwise dd p (shift_linear d p u) (shift_linear d p v)
      (shift_period p u) (shift_period p v) x y a b e q h l w

/-- Stronger than an unspecified relabeling: the common zero-input
number of a state is the state itself in both systems. -/
theorem canonical (u : g 0=0) {x : Nat} (l : x<2^n) :
    label (shift n g) n x=x := by
  have h (t : Nat) : zeros (shift n g) t x=spin n t x := by
    induction t with
    | zero => rfl
    | succ t ih => rw [zeros,shift,u,Nat.xor_zero,ih,spin]
  apply eq_bits (label_bound _ _ _) l
  intro i e
  rw [label_at _ _ e,h,exposed e]

end Bridge

#print axioms Bridge.compose
#print axioms Bridge.spin_mod
#print axioms Bridge.spin_injective
#print axioms Bridge.legal_shift
#print axioms Bridge.shift_scan
#print axioms Bridge.shift_period
#print axioms Bridge.shift_linear
#print axioms Bridge.metric
#print axioms Bridge.canonical
