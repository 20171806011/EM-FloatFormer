import TailCut
namespace Switching
open Rolling Bridge Beacon Window

variable {k b i n : Nat} {u w : Word} {C : Rat} {loss : Rat → Bool → Rat}

def CapLoss (C : Rat) (loss : Rat → Bool → Rat) :=
  ∀ x y, C*loss (prob x) y ≤ if x=y then (0:Rat) else 1

theorem ae_cap : CapLoss 16 ae := by
  intro x y
  cases x <;> cases y <;> decide +kernel

theorem se_cap : CapLoss 256 se := by
  intro x y
  cases x <;> cases y <;> decide +kernel

theorem fee_drop (k i : Nat) (w : Word) : fee k (w.drop i)≤fee k w := by
  induction i generalizing w with
  | zero => rw [List.drop_zero];exact Nat.le_refl _
  | succ i ih =>
    cases w with
    | nil => exact Nat.le_refl _
    | cons a w =>
      rw [List.drop_succ_cons,fee]
      exact Nat.le_trans (ih w) (Nat.le_add_right _ _)

theorem fault_only (p : 0<k) (q : CapLoss C loss) (h : Legal 8 w)
    (d : fee k (firstK k w)≤fee k u) :
    C*loss (reportX k w.length (atW (burst k (3*k/2)) w))
      ((track (hard k) w).testBit 0) ≤ (overflow k u:Rat) := by
  apply Rat.le_trans (q _ _)
  unfold overflow
  by_cases g : 3*k/2 < fee k u
  · rw [ite_eq_left g]
    split <;> decide +kernel
  · have e := good_read p h (by omega : fee k (firstK k w)≤3*k/2)
    rw [ite_eq_right g,readX,e,ite_eq_left rfl]
    decide +kernel

theorem cap_sum (n : Nat) (f : Nat → Rat) (g : Nat → Nat)
    (h : ∀ i, i<n → C*f i≤(g i : Rat)) :
    C*addRat n f≤(total n g : Rat) := by
  induction n with
  | zero => simp [total,addRat]
  | succ n ih =>
    have a := ih (fun i l => h i (by omega))
    have t := h n (by omega)
    rw [total,Rat.natCast_add,addRat,Rat.mul_add]
    grind

theorem old_block_bound (p : 0<k) (q : CapLoss C loss) (a : Legal 8 u) (t : u.length=k) :
    C*addRat k (burstTimed k (burst k (3*k/2)) (reportX k) loss k [] u) ≤
      (↑(k*overflow k u) : Rat) := by
  rw [←sum_const k (overflow k u)]
  apply cap_sum
  intro i _
  have y := (legal_split a (k-i)).2
  dsimp only [burstTimed,seen]
  rw [List.append_nil]
  apply fault_only p q y
  rw [first_short (by rw [List.length_drop,t];omega)]
  exact fee_drop _ _ _

theorem future_bound (p : 0<k) (q : CapLoss C loss) (a : Legal 8 u) (t : u.length=k)
    (s : Legal 8 w) :
    C*addRat (3*k) (burstTimed k (burst k (3*k/2)) (reportX k) loss (3*k) (u++[]) w) ≤
      (↑(3*k*overflow k u) : Rat) := by
  rw [List.append_nil,←sum_const (3*k) (overflow k u)]
  apply cap_sum
  intro i _
  have y := (legal_split s (3*k-i)).2
  dsimp only [burstTimed,seen]
  apply fault_only p q (legal_cat y a)
  rw [first_sufficient (by omega : k≤u.length),first_short (Nat.le_of_eq t)]
  exact Nat.le_refl _

end Switching

#print axioms Switching.ae_cap
#print axioms Switching.se_cap
#print axioms Switching.fee_drop
#print axioms Switching.fault_only
#print axioms Switching.cap_sum
#print axioms Switching.old_block_bound
#print axioms Switching.future_bound
