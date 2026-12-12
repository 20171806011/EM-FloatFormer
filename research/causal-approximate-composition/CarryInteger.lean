import CarryStretch
import CarryGrowth

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n b T U V k m i j p : ℕ} {a : ℕ → ℕ}

def UpTo (n b T U V h i : ℕ) :=
  (i = n → n ≤ h) ∧ i ≤ h+T ∧ i ≤ b*h+U ∧ n-h ≤ b*(n-i)+V

def Reaches (n b T U V m : ℕ) := FitsAt n b (U+1) (b+V) (T+1) 0 m

theorem up_walk (n b T U V : ℕ) :
    ∃ k a, Walk n (UpTo n b T U V) a 0 k :=
  walk_exists (fun _ e d => e.not_ge (d.1 rfl)) (Nat.zero_le _)

theorem up_last (W : Walk n (UpTo n b T U V) a 0 k) (v : 1 ≤ b) (h : i < k) :
    a (i+1) ≤ b*a i+(U+1) ∧ a (i+1) ≤ a i+(T+1) ∧
    n-a i ≤ b*(n-a (i+1))+(b+V) := by
  have z := W.up _ h
  have m : a (i+1) ≤ n := walk_top W h
  have f : UpTo n b T U V (a i) (a (i+1)-1) := by
    rcases eq_or_lt_of_le (show a i ≤ a (i+1)-1 by omega) with t|t
    · rw [← t]
      have p := Nat.mul_le_mul_right (a i) v
      have q := Nat.mul_le_mul_right (n-a i) v
      rw [one_mul] at p q
      unfold UpTo
      omega
    exact W.skip i h _ t (Nat.sub_lt (Nat.zero_lt_of_lt z) (by omega))
  rw [UpTo,show n-(a (i+1)-1) = n-a (i+1)+1 by omega,Nat.mul_succ] at f
  omega

theorem up_need (W : Walk n (UpTo n b T U V) a 0 k) (h : i+1 < k) :
    b*a i+(U+1) ≤ a (i+1) ∨ a i+(T+1) ≤ a (i+1) ∨
    b*(n-a (i+1)-1)+(b+V) < n-a i := by
  have m := (W.up _ h).trans_le (walk_top W h)
  have f := W.need i (by omega)
  have t : b*(n-a (i+1)) = b*(n-a (i+1)-1)+b := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  unfold UpTo at f
  omega

theorem not_short (W : Walk n (UpTo n b T U V) a 0 k) (v : 1 ≤ b)
    (h : i+m < k) : ¬ FitsAt n b (U+1) (b+V) (T+1) (a i) m := by
  induction m generalizing i with
  | zero =>
    intro r
    have f := r 0 0 0 rfl
    have g := (W.up i h).trans_le (walk_top W h)
    simp [stretch] at f
    omega
  | succ m ih =>
    intro r
    have j : i+1 < k := by omega
    exact ih (i := i+1) (by omega)
      (after_first v (W.up _ (by omega)) ((W.up _ j).trans_le (walk_top W j)) (up_need W j) r)

theorem reaches_width (W : Walk n (UpTo n b T U V) a 0 k) (v : 1 ≤ b) :
    Reaches n b T U V m ↔ k ≤ m := by
  constructor
  · intro r
    by_contra! h
    exact not_short W v (i := 0) (m := m) (by omega) (by rw [W.first];exact r)
  intro h
  apply fits_extend v _ h
  have left (i : ℕ) (s : i ≤ k) : a i ≤ stretch b (U+1) 0 i := by
    induction i with
    | zero => exact W.first.le
    | succ i ih =>
      rw [stretch]
      exact (up_last W v s).1.trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (ih (by omega))) _)
  have right (j : ℕ) (s : j ≤ k) : n-a (k-j) ≤ stretch b (b+V) 0 j := by
    induction j with
    | zero => simp [W.done,stretch]
    | succ j ih =>
      have y := (up_last (i := k-(j+1)) W v (by omega)).2.2
      rw [show k-(j+1)+1 = k-j by omega] at y
      rw [stretch]
      exact y.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (ih (by omega))) _)
  have mid (i p : ℕ) (z : i+p ≤ k) : a (i+p) ≤ a i + p*(T+1) := by
    induction p with
    | zero => simp
    | succ p ih =>
      have u := (up_last (i := i+p) W v (by omega)).2.1
      rw [← Nat.add_assoc,Nat.succ_mul]
      have u' := ih (by omega)
      omega
  intro i p j s
  have e := right j (by omega)
  rw [show k-j = i+p by omega] at e
  have w := left i (by omega)
  have q := mid i p (by omega)
  omega

end Carry

#print axioms Carry.up_walk
#print axioms Carry.up_last
#print axioms Carry.up_need
#print axioms Carry.not_short
#print axioms Carry.reaches_width
