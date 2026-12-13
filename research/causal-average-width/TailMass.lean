import ExactBall
namespace Window
open Rolling Bridge Beacon

def allOld : Nat → (Word → Nat) → Nat
  | 0,f => f []
  | n+1,f => allOld n (fun w => total 8 (fun a => f (a::w)))

theorem layout (n : Nat) (f : Word → Nat) : total (8^n) (fun i => f (digits 8 n i))=allOld n f := by
  induction n generalizing f with
  | zero => simp [total,digits,allOld]
  | succ n ih =>
    have t (i j : Nat) (l : j<8) :
        f (digits 8 (n+1) (8*i+j))=f (j::digits 8 n i) := by
      rw [digits,Nat.mul_add_mod,Nat.mod_eq_of_lt l,
        Nat.mul_add_div (by decide :0<8),Nat.div_eq_of_lt l,Nat.add_zero]
    rw [Nat.pow_succ,Nat.mul_comm _ 8,radix_sum,
      eq_sum (fun i _ => eq_sum (t i)),ih (fun w => total 8 (fun a => f (a::w))),allOld]

theorem old_clip : allOld 4 (fun w => min 1296 (weight48 4 [] w))=2900448 := by
  decide +kernel

end Window

#print axioms Window.layout
#print axioms Window.old_clip
