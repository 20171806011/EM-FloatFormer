import ObservationPack
namespace Window
open Rolling Bridge Beacon

variable {k n N j : Nat}

def bright (x : Bool) := if x then 15 else 9
def units (x y : Bool) (a : Nat) :=
  if a=0 then bright x else if a=1 then bright y else (96-bright x-bright y)/6

theorem units_law (x y : Bool) :
    total 8 (units x y)=96 ∧ total 8 (fun a => (units x y a)^2)≤1176 := by
  cases x <;> cases y <;> decide

theorem units_bound (x y : Bool) (a : Nat) : 9≤units x y a ∧ units x y a≤15 := by
  unfold units bright
  cases x <;> cases y <;> split <;> simp <;> try (split <;> decide)

def channel (k : Nat) (h : Word) : Nat → Nat :=
  units ((track (hard k) h).testBit 0) ((track (easy k) h).testBit 0)

/-- A word is stored newest-first; h is the earlier history. -/
def intensity (k : Nat) (h : Word) : Word → Nat
  | [] => 1
  | a::w => intensity k h w * channel k (w++h) a

def actual (k : Nat) (h : Word) (n i : Nat) := intensity k h (digits 8 n i)

theorem sum_span (q n : Nat) (f : Nat → Nat) :
    total (q+n) f=total q f+total n (fun a => f (q+a)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [←Nat.add_assoc, total,ih,total,Nat.add_assoc]

theorem radix_sum (n : Nat) (f : Nat → Nat) :
    total (8*n) f=total n (fun i => total 8 (fun a => f (8*i+a))) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,sum_span,ih]; rfl

theorem appended_index (i : Nat) (u : j<8) :
    actual k h (n+1) (8*i+j) =
      actual k h n i * channel k (digits 8 n i++h) j := by
  rw [actual,digits,Nat.mul_add_mod,Nat.mod_eq_of_lt u,
    Nat.mul_add_div (by decide : 0<8),Nat.div_eq_of_lt u,Nat.add_zero,intensity]
  rfl

theorem normalization (k : Nat) (h : Word) (n : Nat) :
    total (8^n) (actual k h n)=96^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have row (i : Nat) (_ : i<8^n) :
        total 8 (fun a => actual k h (n+1) (8*i+a))=actual k h n i*96 := by
      rw [eq_sum (fun a l => appended_index (h:=h) (k:=k) (n:=n) i l),sum_scale]
      exact congrArg (actual k h n i * ·) (units_law _ _).1
    rw [Nat.pow_succ,Nat.mul_comm _ 8,radix_sum,eq_sum row,sum_right,ih,Nat.pow_succ]

theorem joint_square (k : Nat) (h : Word) (n : Nat) :
    total (8^n) (fun i => (actual k h n i)^2) ≤ 1176^n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have row (i : Nat) (_ : i<8^n) :
        total 8 (fun a => (actual k h (n+1) (8*i+a))^2) ≤ (actual k h n i)^2*1176 := by
      have u (a : Nat) (l : a<8) : (actual k h (n+1) (8*i+a))^2 =
          (actual k h n i)^2*(channel k (digits 8 n i++h) a)^2 := by
        rw [appended_index _ l,Nat.mul_pow]
      rw [eq_sum u,sum_scale]
      exact Nat.mul_le_mul_left _ (units_law _ _).2
    have z := le_sum row
    rw [sum_right] at z
    rw [Nat.pow_succ,Nat.mul_comm _ 8,radix_sum,Nat.pow_succ]
    exact Nat.le_trans z (Nat.mul_le_mul_right _ ih)

end Window

#print axioms Window.units_law
#print axioms Window.units_bound
#print axioms Window.sum_span
#print axioms Window.radix_sum
#print axioms Window.appended_index
#print axioms Window.normalization
#print axioms Window.joint_square
