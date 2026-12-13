import AverageRate
namespace Window
open Rolling Bridge Beacon

variable {k n : Nat} {u v w : Word}

def high48 (x : Bool) := if x then 18 else 6
def row48 (x y : Bool) (a : Nat) :=
  if a=0 then high48 x else if a=1 then high48 y else (48-high48 x-high48 y)/6
def law48 (k : Nat) (w : Word) : Nat → Nat :=
  row48 ((track (hard k) w).testBit 0) ((track (easy k) w).testBit 0)
def weight48 (k : Nat) (u : Word) : Word → Nat
  | [] => 1
  | a::w => weight48 k u w * law48 k (w++u) a
def shared (k : Nat) (u v : Word) : Word → Nat
  | [] => 1
  | a::w => shared k u v w * min (law48 k (w++u) a) (law48 k (w++v) a)

theorem legacy_row (x y z : Bool) : total 8 (row48 x y)=48 ∧
    36≤total 8 (fun i => min (row48 x y i) (row48 x z i)) := by
  cases x <;> cases y <;> cases z <;> decide

theorem minorized (k : Nat) (u v w : Word) :
    shared k u v w≤weight48 k u w ∧ shared k u v w≤weight48 k v w := by
  induction w with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons a w ih =>
    rw [shared,weight48,weight48]
    exact ⟨Nat.mul_le_mul ih.1 (Nat.min_le_left _ _),Nat.mul_le_mul ih.2 (Nat.min_le_right _ _)⟩

theorem exposed (p : 0<k) (a : Legal 8 u) (c : Legal 8 v)
    (d : Legal 8 w) (s : w.length<3*k) :
    ((track (hard k) (w++u)).testBit 0 ^^ (track (hard k) (w++v)).testBit 0) =
    ((track (hard k) u).testBit w.length ^^ (track (hard k) v).testBit w.length) := by
  have pn : 0<3*k := by omega
  have t := discrepancy (by decide :0<8) pn (shift_linear 8 pn (three_zero k))
    (shift_period pn (three_zero k)) (track (hard k) u) (track (hard k) v) d
  rw [Nat.mod_eq_of_lt s,canonical (three_zero k) (legal_shift pn (three_spaced p).bound a),
     canonical (three_zero k) (legal_shift pn (three_spaced p).bound c)] at t
  rw [track_cat,track_cat]
  exact t

theorem legacy_overlap (p : 0<k) (a : Legal 8 u) (c : Legal 8 v) (l : n≤3*k)
    (z : ∀ i, i<n → (track (hard k) u).testBit i=(track (hard k) v).testBit i) :
    36^n≤total (8^n) (fun i => shared k u v (digits 8 n i)) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have row (i : Nat) (_ : i<8^n) : shared k u v (digits 8 n i)*36 ≤
        total 8 (fun j => shared k u v (digits 8 (n+1) (8*i+j))) := by
      obtain ⟨d,s⟩ := digits_ok (by decide :0<8) i n
      have e := exposed p a c d (by omega)
      rw [s,z n (by omega),Bool.xor_self] at e
      have eq (j : Nat) (h : j<8) :
          shared k u v (digits 8 (n+1) (8*i+j)) =
          shared k u v (digits 8 n i)*min
            (law48 k (digits 8 n i++u) j) (law48 k (digits 8 n i++v) j) := by
        rw [digits,Nat.mul_add_mod,Nat.mod_eq_of_lt h,
          Nat.mul_add_div (by decide :0<8),Nat.div_eq_of_lt h,Nat.add_zero,shared]
      rw [eq_sum eq,sum_scale]
      apply Nat.mul_le_mul_left
      unfold law48
      rw [xor_false e]
      exact (legacy_row _ _ _).2
    have y := le_sum row
    rw [sum_right] at y
    rw [Nat.pow_succ 8,Nat.mul_comm _ 8,radix_sum,Nat.pow_succ]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (ih (by omega) (fun i h => z i (by omega)))) y

end Window

#print axioms Window.legacy_row
#print axioms Window.minorized
#print axioms Window.exposed
#print axioms Window.legacy_overlap
