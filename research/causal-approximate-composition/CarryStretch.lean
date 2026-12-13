import CarryCuts

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {b A C g n h m k l x y i j p : ℕ}

def stretch (b A h : ℕ) : ℕ → ℕ
  | 0 => h
  | i+1 => b*stretch b A h i + A

def FitsAt (n b A C g h m : ℕ) :=
  ∀ i p j : ℕ, i+p+j = m →
    n ≤ stretch b A h i + p*g + stretch b C 0 j

theorem stretch_more (v : 1 ≤ b) (h A i : ℕ) :
    stretch b A h i ≤ stretch b A h (i+1) := by
  rw [stretch]
  have d := Nat.mul_le_mul_right (stretch b A h i) v
  rw [one_mul] at d
  omega

theorem stretch_base (v : 1 ≤ b) (h A i : ℕ) :
    h ≤ stretch b A h i := by
  induction i with
  | zero => exact le_rfl
  | succ i z => exact z.trans (stretch_more v _ _ _)

theorem stretch_shift (v : 1 ≤ b) (u : x ≤ y) (A i : ℕ) :
    stretch b A x i + y ≤ stretch b A y i + x := by
  induction i with
  | zero => simp [stretch,add_comm]
  | succ i z =>
    have r := Nat.mul_le_mul_left b z
    rw [Nat.mul_add,Nat.mul_add] at r
    have q := Nat.mul_le_mul_left (b-1) u
    rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul] at q
    have p := Nat.mul_le_mul_right y v
    have p' := Nat.mul_le_mul_right x v
    rw [one_mul] at p p'
    rw [stretch,stretch]
    omega

theorem stretch_first (b A x i : ℕ) :
    stretch b A x (i+1) = stretch b A (b*x+A) i := by
  induction i with
  | zero => rfl
  | succ i z => rw [stretch,z,stretch]

theorem fits_more (v : 1 ≤ b) (r : FitsAt n b A C g h m) :
    FitsAt n b A C g h (m+1) := by
  rintro (_|i) p j s
  · cases p with
    | zero =>
      have w := r 0 0 m (by omega)
      have z := stretch_more v 0 C m
      rw [show j = m+1 by omega]
      omega
    | succ p =>
      have w := r 0 p j (by omega)
      rw [Nat.succ_mul]
      omega
  have w := r i p j (by omega)
  have z := stretch_more v h A i
  omega

theorem fits_extend (v : 1 ≤ b) (r : FitsAt n b A C g h m) (z : m ≤ k) :
    FitsAt n b A C g h k := by
  induction k,z using Nat.le_induction with
  | base => exact r
  | succ _ _ d => exact fits_more v d

theorem after_first (v : 1 ≤ b) (d : x < y) (z : y < n)
    (q : b*x+A ≤ y ∨ x+g ≤ y ∨ b*(n-y-1)+C < n-x)
    (e : FitsAt n b A C g x (m+1)) :
    FitsAt n b A C g y m := by
  intro i p j u
  rcases q with l|l|l
  · have h := e (i+1) p j (by omega)
    rw [stretch_first] at h
    have w := stretch_shift v l A i
    omega
  · have h := e i (p+1) j (by omega)
    rw [Nat.succ_mul] at h
    have w := stretch_shift v d.le A i
    omega
  by_contra! t
  have r := e i p (j+1) (by omega)
  rw [stretch] at r
  have w := stretch_shift v d.le A i
  have f := stretch_base v x A i
  let X := stretch b A x i + p*g - x
  have a : X + stretch b C 0 j ≤ n-y-1 := by unfold X;omega
  have k := Nat.mul_le_mul_left b a
  rw [Nat.mul_add] at k
  have h := Nat.mul_le_mul_right X v
  rw [one_mul] at h
  unfold X at *
  omega

end Carry

#print axioms Carry.stretch_more
#print axioms Carry.stretch_base
#print axioms Carry.stretch_shift
#print axioms Carry.stretch_first
#print axioms Carry.fits_more
#print axioms Carry.fits_extend
#print axioms Carry.after_first
