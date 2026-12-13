import PostBurst
namespace Switching
open Rolling Bridge Beacon Window

variable {k : Nat}

def oldMean (k n : Nat) (f : Word → Nat) :=
  total (8^n) (fun i => actual k [] n i * f (digits 8 n i))

theorem branch (k n : Nat) (f : Word → Nat) :
    oldMean k (n+1) f =
      oldMean k n (fun w => total 8 (fun i => channel k w i*f (i::w))) := by
  unfold oldMean
  rw [Nat.pow_succ,Nat.mul_comm _ 8,radix_sum]
  apply eq_sum
  intro i _
  rw [←sum_scale]
  apply eq_sum
  intro j l
  rw [appended_index i l,List.append_nil,digits,
    Nat.mul_add_mod,Nat.mod_eq_of_lt l,Nat.mul_add_div (by decide :0<8),
    Nat.div_eq_of_lt l,Nat.add_zero,Nat.mul_assoc]

theorem marginal (k n j : Nat) (f : Word → Nat) :
    oldMean k (n+j) (fun w => f (w.drop j))=oldMean k n f*96^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [←Nat.add_assoc,branch]
    have c (w : Word) :
        total 8 (fun i => channel k w i*f ((i::w).drop (j+1)))=f (w.drop j)*96 := by
      rw [show (fun i => channel k w i*f ((i::w).drop (j+1))) =
         (fun i => channel k w i*f (w.drop j)) by rfl,sum_right,Nat.mul_comm]
      rw [show total 8 (channel k w)=96 from (units_law _ _).1]
    have s : oldMean k (n+j) (fun w => f (w.drop j)*96) =
        oldMean k (n+j) (fun w => f (w.drop j))*96 := by
      unfold oldMean
      rw [←sum_right]
      apply eq_sum
      intro i _
      rw [Nat.mul_assoc]
    simp only [c,s,ih,Nat.pow_succ,Nat.mul_assoc]

theorem prefix_marginal (k : Nat) (f : Word → Nat) :
    total (8^(4*k)) (fun i => actual k [] (4*k) i*f (pastBlock k i)) =
      oldMean k k f*96^(3*k) := by
  have t := marginal k k (3*k) f
  rw [show k+3*k=4*k by omega] at t
  exact t

theorem mean_bound (k n : Nat) : 12*oldMean k n (fee k) ≤ 17*n*96^n := by
  induction n with
  | zero => simp [oldMean,actual,total,digits,fee]
  | succ n ih =>
    rw [branch]
    have cost (w : Word) :
        total 8 (fun i => channel k w i*fee k (i::w)) ≤ 96*fee k w+136 := by
      simp only [fee,Nat.mul_add,sum_add,sum_right]
      rw [show total 8 (channel k w)=96 from (units_law _ _).1]
      exact Nat.add_le_add_left (moments _ _).1 _
    have row (i : Nat) (_ : i<8^n) :
        actual k [] n i * total 8 (fun a => channel k (digits 8 n i) a*fee k (a::digits 8 n i)) ≤
        96*(actual k [] n i * fee k (digits 8 n i)) + actual k [] n i*136 := by
      have z := Nat.mul_le_mul_left (actual k [] n i) (cost (digits 8 n i))
      rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm _ 96,Nat.mul_assoc] at z
      exact z
    have y := le_sum row
    rw [sum_add,sum_scale,sum_right,normalization] at y
    unfold oldMean at *
    dsimp only
    rw [Nat.pow_succ,Nat.mul_add 17,Nat.add_mul,←Nat.mul_assoc (17*n),Nat.mul_one]
    omega

end Switching

#print axioms Switching.branch
#print axioms Switching.marginal
#print axioms Switching.prefix_marginal
#print axioms Switching.mean_bound
