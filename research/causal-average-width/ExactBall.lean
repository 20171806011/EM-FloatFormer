import LightHistory
namespace Window
open Rolling Bridge Beacon

variable {k b n N r : Nat}

def ball : Nat → Nat → Nat
  | 0,_ => 1
  | n+1,0 => ball n 0
  | n+1,r+1 => ball n (r+1) + ball n r

theorem ball_mono (n m r : Nat) (l : n≤m) : ball n r≤ball m r := by
  induction m with
  | zero => rw [show n=0 by omega];exact Nat.le_refl _
  | succ m ih =>
    by_cases z : n=m+1
    · rw [z];exact Nat.le_refl _
    apply Nat.le_trans (ih (by omega))
    cases r <;> rw [ball] <;> omega

theorem weight_le (p x : Reg b) (n : Nat) : weight 1 2 p x n≤2^n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [weight,Nat.pow_succ]
    apply Nat.mul_le_mul ih
    unfold factor
    split <;> decide

theorem ball_count (p : Reg b) (tag : Nat → Reg b) (P : Nat → Prop)
    (ub : n≤b) (same : Tail N n P tag)
    (separate : ∀ i j, i<N → j<N → P i → P j → tag i=tag j → i=j)
    (close : ∀ i, i<N → P i → 2^n≤2^r*weight 1 2 p (tag i) n) :
    total N (fun i => hit (P i)) ≤ ball n r := by
  induction n generalizing P r with
  | zero =>
    rw [ball]
    apply one_hit
    intro i j l q hi hj
    apply separate i j l q hi hj
    funext x
    have g := same i j l q hi hj x.val (by omega) x.isLt
    simpa [bit,x.isLt] using g
  | succ n ih =>
    let A := fun i => P i ∧ bit p n=bit (tag i) n
    let D := fun i => P i ∧ bit p n≠bit (tag i) n
    have a : Tail N n A tag := by
      intro i j ei ej hi hj r e g
      by_cases t : r=n
      · exact t.symm ▸ (hi.2.symm.trans hj.2)
      · exact same i j ei ej hi.1 hj.1 r (by omega) g
    have c : Tail N n D tag := by
      intro i j ei ej hi hj r e g
      by_cases t : r=n
      · subst r
        have t := hi.2
        have h := hj.2
        exact (Bool.eq_not_of_ne (Ne.symm t)).trans (Bool.eq_not_of_ne (Ne.symm h)).symm
      · exact same i j ei ej hi.1 hj.1 r (by omega) g
    have s (i : Nat) (_ : i<N) : hit (P i)=hit (A i)+hit (D i) := by
      unfold A D hit
      by_cases x : P i <;> by_cases y : bit p n=bit (tag i) n <;> simp [x,y]
    rw [eq_sum s,sum_add]
    have a1 : total N (fun i => hit (A i))≤ball n r := by
      apply ih A (by omega) a (fun i j l q x y => separate i j l q x.1 y.1)
      intro i l h
      have t := close i l h.1
      rw [weight,factor,ite_eq_left h.2,←Nat.mul_assoc,Nat.pow_succ] at t
      omega
    have c1 (i : Nat) (l : i<N) (h : D i) : 2^(n+1)≤2^r*weight 1 2 p (tag i) n := by
      have t := close i l h.1
      rw [weight,factor,ite_eq_right h.2,Nat.mul_one] at t
      exact t
    cases r with
    | zero =>
      have f (i : Nat) (l : i<N) : hit (D i)=0 := by
        have no : ¬ D i := by
          intro h
          have t := c1 i l h
          rw [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at t
          have z := weight_le p (tag i) n
          have pos := Nat.pow_pos (n:=n) (by decide :0<2)
          omega
        simp [hit,no]
      rw [eq_sum f,sum_const,Nat.mul_zero,Nat.add_zero,ball]
      exact a1
    | succ r =>
      rw [ball]
      apply Nat.add_le_add a1
      apply ih D (by omega) c (fun i j l q x y => separate i j l q x.1 y.1)
      intro i l h
      have t := c1 i l h
      rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_right_comm] at t
      omega

end Window

#print axioms Window.ball_mono
#print axioms Window.weight_le
#print axioms Window.ball_count
